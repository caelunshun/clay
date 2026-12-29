use crate::{
    base::{Diag, ErrorGuaranteed, HasSpan as _, LeafDiag, Level, Span, Symbol},
    hir_builder::{
        resolver::{BaseModuleTree, FrozenModuleTree, PathFmtMode, PathModuleTree},
        utils::NameMap,
    },
    symbol,
    syntax::{
        ast::{
            AstBarePath, AstNamedSpec, AstTraitClause, AstTraitClauseList, AstTraitOutlivesClause,
            AstTy, AstTyKind, AstTyOrRe, Lifetime, OutlivesKind,
        },
        defs2::{AdtId, DefId, TraitId, TypeAliasId},
        types::{
            DebruijnAbsolute, DebruijnTop, HrtbDebruijn, RegionGeneric, RelationDirection,
            SigAdtInstance, SigHrtbBinder, SigProjectType, SigRe, SigReKind, SigTraitClause,
            SigTraitClauseKind, SigTraitClauseList, SigTraitSpec, SigTy, SigTyKind, SigTyList,
            SigTyOrRe, TypeGeneric,
        },
    },
    utils::salsa::{ListIntern, ListInternExt as _},
};
use balsa::{Obj, Session};

// === Queries === //

// TODO

// === HirBuildTypeIntraCtxt === //

pub struct HirBuildTypeIntraCtxt<'a> {
    session: &'a Session,
    target: DefId,
    generic_debruijn: DebruijnTop,
    generic_ty_names: NameMap<Symbol, DefinedGenericTy>,
    generic_re_names: NameMap<Symbol, DefinedGenericRe>,
}

#[derive(Debug, Copy, Clone)]
pub enum DefinedGenericTy {
    Sig(Obj<TypeGeneric>),
    Hrtb(Span, DebruijnAbsolute),
}

impl DefinedGenericTy {
    pub fn span(self, s: &Session) -> Span {
        match self {
            DefinedGenericTy::Sig(def) => def.r(s).span,
            DefinedGenericTy::Hrtb(span, _) => span,
        }
    }
}

#[derive(Debug, Copy, Clone)]
pub enum DefinedGenericRe {
    Sig(Obj<RegionGeneric>),
    Hrtb(Span, DebruijnAbsolute),
}

impl DefinedGenericRe {
    pub fn span(self, s: &Session) -> Span {
        match self {
            DefinedGenericRe::Sig(def) => def.r(s).span,
            DefinedGenericRe::Hrtb(span, _) => span,
        }
    }
}

impl HirBuildTypeIntraCtxt<'_> {
    pub fn scoped<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let old_top = self.generic_debruijn.clone();
        self.generic_ty_names.push_rib();
        self.generic_re_names.push_rib();

        let ret = f(self);

        self.generic_ty_names.pop_rib();
        self.generic_re_names.pop_rib();
        self.generic_debruijn = old_top;

        ret
    }
}

// === Name Resolution === //

#[derive(Debug, Copy, Clone)]
pub enum TyPathResolution {
    GenericSig(Obj<TypeGeneric>),
    GenericHrtb(HrtbDebruijn),
    Adt(AdtId),
    TypeAlias(TypeAliasId),
    Trait(TraitId),
    Other(DefId),
}

impl HirBuildTypeIntraCtxt<'_> {
    pub fn resolve_ty_item_path(
        &self,
        path: &AstBarePath,
    ) -> Result<TyPathResolution, ErrorGuaranteed> {
        let s = self.session;
        let mut resolver = FrozenModuleTree(s);

        if let Some(first) = path.parts.first()
            && let Some(first) = first.ident()
            && let Some(generic) = self.generic_ty_names.lookup(first.text)
        {
            if let Some(subsequent) = path.parts.get(1) {
                Diag::span_err(
                    subsequent.span(),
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

        let target = resolver.resolve_bare_path(self.target, path)?.typed(s);

        if let Some(id) = AdtId::try_downcast(target) {
            return Ok(TyPathResolution::Adt(id));
        }

        if let Some(id) = target.as_type_alias() {
            return Ok(TyPathResolution::TypeAlias(id));
        }

        if let Some(id) = target.as_trait() {
            return Ok(TyPathResolution::Trait(id));
        }

        Ok(TyPathResolution::Other(target.raw()))
    }

    pub fn resolve_ty_item_path_as_trait(
        &self,
        path: &AstBarePath,
    ) -> Result<TraitId, ErrorGuaranteed> {
        let s = self.session;

        let offending_item = match self.resolve_ty_item_path(path)? {
            TyPathResolution::Trait(def) => return Ok(def),
            TyPathResolution::GenericSig(_) | TyPathResolution::GenericHrtb(_) => {
                return Err(
                    Diag::span_err(path.span, "expected type, found generic parameter").emit(),
                );
            }
            TyPathResolution::Adt(def) => def.raw(),
            TyPathResolution::TypeAlias(def) => def.raw(),
            TyPathResolution::Other(def) => def,
        };

        Err(Diag::span_err(
            path.span,
            format_args!(
                "expected trait, found {}",
                FrozenModuleTree(s).bare_what_path(
                    PathFmtMode::PUBLIC_FOR_DIAG.to_opts(Some(self.target)),
                    offending_item,
                ),
            ),
        )
        .emit())
    }
}

// === Type Lowering === //

impl HirBuildTypeIntraCtxt<'_> {
    pub fn lower_ty_or_re(&mut self, ast: &AstTyOrRe) -> SigTyOrRe {
        match ast {
            AstTyOrRe::Re(ast) => SigTyOrRe::Re(self.lower_re(ast)),
            AstTyOrRe::Ty(ast) => SigTyOrRe::Ty(self.lower_ty(ast)),
        }
    }

    pub fn lower_re(&mut self, ast: &Lifetime) -> SigRe {
        if let Some(generic) = self.generic_re_names.lookup(ast.name) {
            return match *generic {
                DefinedGenericRe::Sig(generic) => SigReKind::Generic(generic).wrap(ast.span),
                DefinedGenericRe::Hrtb(_span, pos) => {
                    SigReKind::HrtbVar(HrtbDebruijn(self.generic_debruijn.make_relative(pos)))
                        .wrap(ast.span)
                }
            };
        }

        // TODO: Use actual keyword lifetimes
        if ast.name == symbol!("gc") {
            return SigReKind::Gc.wrap(ast.span);
        }

        if ast.name == symbol!("_") {
            return SigReKind::Infer.wrap(ast.span);
        }

        todo!()
    }

    pub fn lower_opt_ty(&mut self, ast: Option<&AstTy>) -> Option<SigTy> {
        ast.map(|ast| self.lower_ty(ast))
    }

    pub fn lower_ty(&mut self, ast: &AstTy) -> SigTy {
        let s = self.session;

        match &ast.kind {
            AstTyKind::This => SigTyKind::SelfTy.wrap(s, ast.span),
            AstTyKind::Name(path, generics) => {
                let resolver = FrozenModuleTree(s);

                match self.resolve_ty_item_path(path) {
                    Ok(TyPathResolution::Adt(def)) => {
                        let params = self.lower_generics_of_entirely_positional(
                            def.raw(),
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
                                resolver.display_path(def.r(s).item),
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
                    None => SigReKind::Infer.wrap(ast.span.shrink_to_lo()),
                },
                muta.as_muta(),
                self.lower_ty(pointee),
            )
            .wrap(s, ast.span),
            AstTyKind::Trait(lifetime, muta, spec) => SigTyKind::Trait(
                match lifetime {
                    Some(ast) => self.lower_re(ast),
                    None => SigReKind::Infer.wrap(ast.span.shrink_to_lo()),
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
                    as_spec: spec,
                    assoc_span: assoc.span,
                    assoc_idx: assoc_generic.r(s).binder.idx,
                })
                .wrap(s, ast.span)
            }
            AstTyKind::Infer => SigTyKind::Infer.wrap(s, ast.span),
            AstTyKind::Error(error) => SigTyKind::Error(*error).wrap(s, ast.span),
        }
    }

    pub fn lower_tys(&mut self, ast: &[AstTy]) -> SigTyList {
        let s = self.session;

        ast.iter().map(|ast| self.lower_ty(ast)).intern_iter(s)
    }
}

// === Trait Clause Lowering === //

impl HirBuildTypeIntraCtxt<'_> {
    pub fn lower_clauses(&mut self, ast: Option<&AstTraitClauseList>) -> SigTraitClauseList {
        let s = self.session;

        let Some(ast) = ast else {
            return SigTraitClauseList {
                span: Span::DUMMY,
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
            span: ast.span,
            elems: ListIntern::new_slice(s, &clauses),
        }
    }

    pub fn lower_clause(
        &mut self,
        ast: &AstTraitClause,
    ) -> Result<SigTraitClause, ErrorGuaranteed> {
        match ast {
            AstTraitClause::Outlives(AstTraitOutlivesClause { span, kind, other }) => {
                Ok(SigTraitClause {
                    span: *span,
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
                    span: spec.span,
                    kind: SigTraitClauseKind::Trait(SigHrtbBinder {
                        defs_span: spec.binder.as_ref().map_or(Span::DUMMY, |ast| ast.span),
                        defs,
                        inner,
                    }),
                })
            }
        }
    }

    pub fn lower_trait_spec(
        &mut self,
        ast: &AstNamedSpec,
    ) -> Result<SigTraitSpec, ErrorGuaranteed> {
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
            span: ast.span,
            def,
            params,
        })
    }
}
