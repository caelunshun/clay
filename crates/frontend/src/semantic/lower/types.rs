use crate::{
    base::{Diag, ErrorGuaranteed, HasSpan as _, LeafDiag, Level, Span},
    parse::{
        ast::{
            AstBarePath, AstNamedSpec, AstTraitClause, AstTraitClauseList, AstTraitOutlivesClause,
            AstTy, AstTyKind, AstTyOrRe, OutlivesKind,
        },
        token::Lifetime,
    },
    semantic::{
        lower::{
            entry::{DefinedGenericRe, DefinedGenericTy, IntraItemLowerCtxt},
            modules::{FrozenModuleResolver, PathResolver as _},
        },
        syntax::{
            AdtItem, HrtbDebruijn, Item, ItemKind, RelationDirection, SigAdtInstance,
            SigHrtbBinder, SigProjectType, SigRe, SigReKind, SigTraitClause, SigTraitClauseKind,
            SigTraitClauseList, SigTraitSpec, SigTy, SigTyKind, SigTyList, SigTyOrRe, TraitItem,
            TypeAliasItem, TypeGeneric,
        },
    },
    symbol,
    utils::salsa::{ListIntern, ListInternExt},
};
use balsa::Obj;
use salsa::SalsaValue;

// === Name Resolution === //

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum TyPathResolution<'db> {
    GenericSig(Obj<'db, TypeGeneric<'db>>),
    GenericHrtb(HrtbDebruijn),
    Adt(Obj<'db, AdtItem<'db>>),
    Trait(Obj<'db, TraitItem<'db>>),
    TypeAlias(Obj<'db, TypeAliasItem<'db>>),
    Other(Obj<'db, Item<'db>>),
}

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn resolve_ty_item_path(
        &self,
        path: &AstBarePath<'db>,
    ) -> Result<TyPathResolution<'db>, ErrorGuaranteed> {
        let s = self.session;
        let mut resolver = FrozenModuleResolver(s);

        if let Some(first) = path.parts.first()
            && let Some(first) = first.ident()
            && let Some(generic) = self.generic_ty_names.lookup(first.text)
        {
            if let Some(subsequent) = path.parts.get(1) {
                Diag::span_err(
                    subsequent.span(s),
                    "generic types cannot be accessed like modules",
                )
                .emit();
            }

            return Ok(match *generic {
                DefinedGenericTy::Sig(generic) => TyPathResolution::GenericSig(generic),
                DefinedGenericTy::Hrtb(_span, pos) => TyPathResolution::GenericHrtb(HrtbDebruijn(
                    self.generic_debruijn.make_relative(pos),
                )),
            });
        }

        let target = resolver.resolve_bare_path(self.root, self.scope, path)?;

        match *target.r(s).kind {
            ItemKind::Adt(def) => Ok(TyPathResolution::Adt(def)),
            ItemKind::Trait(def) => Ok(TyPathResolution::Trait(def)),
            ItemKind::TypeAlias(def) => Ok(TyPathResolution::TypeAlias(def)),
            ItemKind::Module(_)
            | ItemKind::EnumVariant(_)
            | ItemKind::Impl(_)
            | ItemKind::Fn(_) => Ok(TyPathResolution::Other(target)),
        }
    }

    pub fn resolve_ty_item_path_as_trait(
        &self,
        path: &AstBarePath<'db>,
    ) -> Result<Obj<'db, TraitItem<'db>>, ErrorGuaranteed> {
        let s = self.session;

        let offending_item = match self.resolve_ty_item_path(path)? {
            TyPathResolution::Trait(def) => return Ok(def),
            TyPathResolution::GenericSig(_) | TyPathResolution::GenericHrtb(_) => {
                return Err(
                    Diag::span_err(path.span, "expected type, found generic parameter").emit(),
                );
            }
            TyPathResolution::Adt(def) => def.r(s).item,
            TyPathResolution::TypeAlias(def) => def.r(s).item,
            TyPathResolution::Other(item) => item,
        };

        Err(Diag::span_err(
            path.span,
            format_args!(
                "expected trait, found {}",
                offending_item.r(s).bare_category_path(s),
            ),
        )
        .emit())
    }
}

// === Type Lowering === //

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn lower_ty_or_re(&mut self, ast: &AstTyOrRe<'db>) -> SigTyOrRe<'db> {
        match ast {
            AstTyOrRe::Re(ast) => SigTyOrRe::Re(self.lower_re(ast)),
            AstTyOrRe::Ty(ast) => SigTyOrRe::Ty(self.lower_ty(ast)),
        }
    }

    pub fn lower_re(&mut self, ast: &Lifetime<'db>) -> SigRe<'db> {
        let s = self.session;

        if let Some(generic) = self.generic_re_names.lookup(ast.name) {
            return match *generic {
                DefinedGenericRe::Sig(generic) => SigReKind::Generic(generic).wrap(ast.span(s)),
                DefinedGenericRe::Hrtb(_span, pos) => {
                    SigReKind::HrtbVar(HrtbDebruijn(self.generic_debruijn.make_relative(pos)))
                        .wrap(ast.span(s))
                }
            };
        }

        // TODO: Use actual keyword lifetimes
        if ast.name == symbol!(s, "gc") {
            return SigReKind::Gc.wrap(ast.span(s));
        }

        if ast.name == symbol!(s, "_") {
            return SigReKind::Infer.wrap(ast.span(s));
        }

        todo!()
    }

    pub fn lower_opt_ty(&mut self, ast: Option<&AstTy<'db>>) -> Option<SigTy<'db>> {
        ast.map(|ast| self.lower_ty(ast))
    }

    pub fn lower_ty(&mut self, ast: &AstTy<'db>) -> SigTy<'db> {
        let s = self.session;

        match &ast.kind {
            AstTyKind::This => SigTyKind::SelfTy.wrap(s, ast.span),
            AstTyKind::Name(path, generics) => {
                let resolver = FrozenModuleResolver(s);

                match self.resolve_ty_item_path(path) {
                    Ok(TyPathResolution::Adt(def)) => {
                        let params = self.lower_generics_of_entirely_positional(
                            def.r(s).item,
                            def.r(s).generics,
                            ast.span,
                            generics.as_ref().map_or(&[][..], |v| &v.list),
                        );

                        SigTyKind::Adt(SigAdtInstance { def, params }).wrap(s, ast.span)
                    }
                    Ok(TyPathResolution::GenericSig(def)) => {
                        SigTyKind::Generic(def).wrap(s, ast.span)
                    }
                    Ok(TyPathResolution::GenericHrtb(rel)) => {
                        SigTyKind::HrtbVar(rel).wrap(s, ast.span)
                    }
                    Ok(TyPathResolution::TypeAlias(def)) => {
                        let params = self.lower_generics_of_entirely_positional(
                            def.r(s).item,
                            def.r(s).generics,
                            ast.span,
                            generics.as_ref().map_or(&[][..], |v| &v.list),
                        );

                        SigTyKind::Alias(def, params).wrap(s, ast.span)
                    }
                    Ok(TyPathResolution::Trait(def)) => SigTyKind::Error(
                        Diag::span_err(
                            ast.span,
                            format_args!(
                                "expected a struct, enum, or type alias, found trait `{}`",
                                resolver.path(def.r(s).item),
                            ),
                        )
                        .child(LeafDiag::new(
                            Level::Help,
                            "consider prefixing the trait with `dyn`",
                        ))
                        .emit(),
                    )
                    .wrap(s, ast.span),
                    Ok(TyPathResolution::Other(def)) => SigTyKind::Error(
                        Diag::span_err(
                            ast.span,
                            format_args!(
                                "expected a struct, enum, or type alias, found {}",
                                def.r(s).bare_category_path(s),
                            ),
                        )
                        .emit(),
                    )
                    .wrap(s, ast.span),
                    Err(err) => SigTyKind::Error(err).wrap(s, ast.span),
                }
            }
            AstTyKind::Reference(lifetime, muta, pointee) => SigTyKind::Reference(
                match lifetime {
                    Some(ast) => self.lower_re(ast),
                    None => SigReKind::Infer.wrap(ast.span.shrink_to_lo(s)),
                },
                muta.as_muta(),
                self.lower_ty(pointee),
            )
            .wrap(s, ast.span),
            AstTyKind::Trait(lifetime, muta, spec) => SigTyKind::Trait(
                match lifetime {
                    Some(ast) => self.lower_re(ast),
                    None => SigReKind::Infer.wrap(ast.span.shrink_to_lo(s)),
                },
                muta.as_muta(),
                self.lower_clauses(Some(spec)),
            )
            .wrap(s, ast.span),
            AstTyKind::Paren(ast) => self.lower_ty(ast),
            AstTyKind::Tuple(items) => SigTyKind::Tuple(self.lower_tys(items)).wrap(s, ast.span),
            AstTyKind::Project(target, spec, assoc) => {
                let target = self.lower_ty(target);
                let spec = match self.lower_trait_spec(spec) {
                    Ok(spec) => spec,
                    Err(error) => return SigTyKind::Error(error).wrap(s, ast.span),
                };

                let Some(assoc_generic) = spec.def.r(s).associated_types.get(&assoc.text) else {
                    return SigTyKind::Error(
                        Diag::span_err(assoc.span, "no such associated type").emit(),
                    )
                    .wrap(s, ast.span);
                };

                SigTyKind::Project(SigProjectType {
                    target,
                    spec,
                    assoc_span: assoc.span(s).to_hashable(),
                    assoc_idx: assoc_generic.r(s).binder.idx,
                })
                .wrap(s, ast.span)
            }
            AstTyKind::Infer => SigTyKind::Infer.wrap(s, ast.span),
            AstTyKind::Error(error) => SigTyKind::Error(*error).wrap(s, ast.span),
        }
    }

    pub fn lower_tys(&mut self, ast: &[AstTy<'db>]) -> SigTyList<'db> {
        let s = self.session;

        ast.iter().map(|ast| self.lower_ty(ast)).intern_iter(s)
    }
}

// === Trait Clause Lowering === //

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn lower_clauses(
        &mut self,
        ast: Option<&AstTraitClauseList<'db>>,
    ) -> SigTraitClauseList<'db> {
        let s = self.session;

        let Some(ast) = ast else {
            return SigTraitClauseList {
                span: Span::dummy(s).to_hashable(),
                elems: ListIntern::new_empty(s),
            };
        };

        let mut clauses = Vec::new();

        for ast in &ast.clauses {
            let Ok(ast) = ast else {
                continue;
            };

            let Ok(clause) = self.lower_clause(ast) else {
                continue;
            };

            clauses.push(clause);
        }

        SigTraitClauseList {
            span: ast.span.to_hashable(),
            elems: ListIntern::new_slice(s, &clauses),
        }
    }

    pub fn lower_clause(
        &mut self,
        ast: &AstTraitClause<'db>,
    ) -> Result<SigTraitClause<'db>, ErrorGuaranteed> {
        let s = self.session;

        match ast {
            AstTraitClause::Outlives(AstTraitOutlivesClause { span, kind, other }) => {
                Ok(SigTraitClause {
                    span: span.to_hashable(),
                    kind: SigTraitClauseKind::Outlives(
                        match kind {
                            OutlivesKind::Shorter => RelationDirection::RhsOntoLhs,
                            OutlivesKind::Longer => RelationDirection::LhsOntoRhs,
                        },
                        self.lower_ty_or_re(other),
                    ),
                })
            }
            AstTraitClause::Trait(spec) => {
                let binder_params = spec.binder.as_ref().map(|v| &v.params);

                self.check_hrtb_def_ast_for_duplicates(binder_params);

                let (defs, inner) = self.scoped(|this| {
                    this.define_hrtb_defs_for_ast(binder_params);

                    (
                        this.lower_hrtb_def_clauses(binder_params),
                        this.lower_trait_spec(&spec.spec),
                    )
                });
                let inner = inner?;

                Ok(SigTraitClause {
                    span: spec.span.to_hashable(),
                    kind: SigTraitClauseKind::Trait(SigHrtbBinder {
                        defs_span: spec
                            .binder
                            .as_ref()
                            .map_or(Span::dummy(s).to_hashable(), |ast| ast.span.to_hashable()),
                        defs,
                        inner,
                    }),
                })
            }
        }
    }

    pub fn lower_trait_spec(
        &mut self,
        ast: &AstNamedSpec<'db>,
    ) -> Result<SigTraitSpec<'db>, ErrorGuaranteed> {
        let s = self.session;

        // Figure out which trait we're talking about.
        let def = self.resolve_ty_item_path_as_trait(&ast.path)?;

        // Lower generic parameters.
        let (positional, associated) =
            self.lower_generic_params_syntactic(ast.params.as_ref().map_or(&[][..], |v| &v.list));

        let params = self.normalize_positional_generic_arity(
            *def.r(s).generics,
            Some(*def.r(s).regular_generic_count),
            ast.span,
            &positional,
        );
        let mut params = self.construct_trait_spec_from_positionals(def, params);

        self.lower_associated_type_generic_params(def, &mut params, &associated);

        let params = ListIntern::new_slice(s, &params);

        Ok(SigTraitSpec {
            span: ast.span.to_hashable(),
            def,
            params,
        })
    }
}
