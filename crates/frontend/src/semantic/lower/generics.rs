use crate::{
    base::{Diag, ErrorGuaranteed, LeafDiag, Level, Span, Symbol},
    parse::{
        ast::{
            AstGenericDef, AstGenericParam, AstGenericParamKind, AstGenericParamList,
            AstImplLikeBody, AstImplLikeMemberKind, AstTraitClauseList, AstTy, AstTyKind,
        },
        token::Ident,
    },
    semantic::{
        lower::entry::{
            DefinedGenericRe, DefinedGenericTy, InterItemLowerCtxt, IntraItemLowerCtxt,
        },
        syntax::{
            AnyGeneric, AnyGenericIdent, GenericBinder, Item, RegionGeneric, SigGenericList,
            SigHrtbDebruijnDef, SigHrtbDebruijnDefList, SigReKind, SigTraitClauseList,
            SigTraitInstance, SigTraitParam, SigTraitParamKind, SigTraitParamList, SigTyKind,
            SigTyOrRe, TraitItem, TyOrReKind, TypeGeneric,
        },
    },
    symbol,
    utils::{
        format::{SimpleListFormatGlue, format_list},
        salsa::{ListIntern, ListInternExt},
    },
};
use balsa::{LateInit, Obj, ObjBuilder, ObjPointee as _, Session};
use clay_core::FastHashMap;
use hashbrown::hash_map;
use salsa::SalsaValue;
use std::iter;

// === Generic definition lowering === //

fn lower_generic_defs<'db, 'ast>(
    builder: &ObjBuilder<'db>,
    binder: &mut GenericBinder<'db>,
    ast: &'ast AstGenericParamList<'db>,
    generic_clause_lists: &mut Vec<Option<&'ast AstTraitClauseList<'db>>>,
) {
    for def in &ast.list {
        let Some(def_kind) = def.kind.as_generic_def() else {
            Diag::span_err(def.span, "expected generic parameter definition").emit();
            continue;
        };

        match def_kind {
            AstGenericDef::Re(lifetime, clauses) => {
                binder.defs.push(AnyGeneric::Re(
                    RegionGeneric {
                        span: def.span,
                        lifetime,
                        binder: LateInit::uninit(),
                        clauses: LateInit::uninit(),
                    }
                    .alloc_obj(builder),
                ));

                generic_clause_lists.push(clauses);
            }
            AstGenericDef::Ty(ident, clauses) => {
                binder.defs.push(AnyGeneric::Ty(
                    TypeGeneric {
                        span: def.span,
                        ident,
                        binder: LateInit::uninit(),
                        clauses: LateInit::uninit(),
                    }
                    .alloc_obj(builder),
                ));

                generic_clause_lists.push(clauses);
            }
        }
    }
}

fn check_generic_defs_for_duplicates<'db>(defs: impl IntoIterator<Item = AnyGenericIdent<'db>>) {
    let mut bound_re_names = FastHashMap::default();
    let mut bound_ty_names = FastHashMap::default();

    for def in defs {
        match def {
            AnyGenericIdent::Re(def) => {
                if let Some(replaced) = bound_re_names.insert(def.name, def) {
                    Diag::span_err(def.span.inner(), "generic name used more than once")
                        .child(LeafDiag::span_note(
                            replaced.span.inner(),
                            "name previously used here",
                        ))
                        .emit();
                }
            }
            AnyGenericIdent::Ty(def) => {
                if let Some(replaced) = bound_ty_names.insert(def.text, def) {
                    Diag::span_err(def.span, "generic name used more than once")
                        .child(LeafDiag::span_note(
                            replaced.span,
                            "name previously used here",
                        ))
                        .emit();
                }
            }
        }
    }
}

impl<'db, 'ast> InterItemLowerCtxt<'db, '_, '_, 'ast> {
    pub fn lower_generic_defs(
        &mut self,
        binder: &mut GenericBinder<'db>,
        ast: &'ast AstGenericParamList<'db>,
        generic_clause_lists: &mut Vec<Option<&'ast AstTraitClauseList<'db>>>,
    ) {
        lower_generic_defs(self.hir_builder, binder, ast, generic_clause_lists);
    }

    pub fn seal_generic_binder_with_checks(
        &mut self,
        binder: GenericBinder<'db>,
    ) -> Obj<'db, GenericBinder<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        check_generic_defs_for_duplicates(binder.defs.iter().map(|def| def.ident(s)));

        binder.seal(builder)
    }
}

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn lower_simple_generic_defs(
        &mut self,
        ast: Option<&AstGenericParamList<'db>>,
    ) -> Obj<'db, GenericBinder<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        let mut binder = GenericBinder::default();
        let mut generic_clause_lists = Vec::new();

        if let Some(ast) = ast {
            lower_generic_defs(builder, &mut binder, ast, &mut generic_clause_lists);
        }

        check_generic_defs_for_duplicates(binder.defs.iter().map(|def| def.ident(s)));

        let binder = binder.seal(builder);

        self.scoped(|this| {
            this.define_generics_in_binder(binder);
            this.lower_generic_def_clauses(binder, &generic_clause_lists);
        });

        binder
    }

    pub fn define_generics_in_binder(&mut self, binder: Obj<'db, GenericBinder<'db>>) {
        let s = self.session;

        for generic in &binder.r(s).defs {
            match generic {
                AnyGeneric::Re(generic) => {
                    self.generic_re_names
                        .define(generic.r(s).lifetime.name, DefinedGenericRe::Sig(*generic));
                }
                AnyGeneric::Ty(generic) => {
                    self.generic_ty_names
                        .define(generic.r(s).ident.text, DefinedGenericTy::Sig(*generic));
                }
            }
        }
    }

    pub fn lower_generic_def_clauses(
        &mut self,
        generics: Obj<'db, GenericBinder<'db>>,
        clause_lists: &[Option<&AstTraitClauseList<'db>>],
    ) {
        let s = self.session;

        for (&generic, &clause_list) in generics.r(s).defs.iter().zip(clause_lists) {
            match generic {
                AnyGeneric::Re(generic) => {
                    LateInit::init(s, &generic.r(s).clauses, self.lower_clauses(clause_list));
                }
                AnyGeneric::Ty(generic) => {
                    LateInit::init(s, &generic.r(s).clauses, self.lower_clauses(clause_list));
                }
            }
        }
    }

    pub fn define_hrtb_defs_for_ast(&mut self, ast: Option<&AstGenericParamList<'db>>) {
        let Some(ast) = ast else {
            return;
        };

        let range = self.generic_debruijn.move_inwards_by(ast.list.len());

        for (idx, def) in ast.list.iter().enumerate() {
            let Some(def_kind) = def.kind.as_generic_def() else {
                Diag::span_err(def.span, "expected generic parameter definition").emit();
                continue;
            };

            match def_kind {
                AstGenericDef::Re(lifetime, _clauses) => {
                    self.generic_re_names.define(
                        lifetime.name,
                        DefinedGenericRe::Hrtb(lifetime.span.inner(), range.at(idx)),
                    );
                }
                AstGenericDef::Ty(ident, _clauses) => {
                    self.generic_ty_names.define(
                        ident.text,
                        DefinedGenericTy::Hrtb(ident.span, range.at(idx)),
                    );
                }
            }
        }
    }

    pub fn check_hrtb_def_ast_for_duplicates(&mut self, ast: Option<&AstGenericParamList<'db>>) {
        let Some(ast) = ast else {
            return;
        };

        check_generic_defs_for_duplicates(ast.list.iter().filter_map(|ast| {
            Some(match ast.kind.as_generic_def()? {
                AstGenericDef::Re(lifetime, _clauses) => AnyGenericIdent::Re(lifetime),
                AstGenericDef::Ty(ident, _clauses) => AnyGenericIdent::Ty(ident),
            })
        }));
    }

    pub fn lower_hrtb_def_clauses(
        &mut self,
        ast: Option<&AstGenericParamList<'db>>,
    ) -> SigHrtbDebruijnDefList<'db> {
        let s = self.session;

        let Some(ast) = ast else {
            return ListIntern::new_empty(s);
        };

        ast.list
            .iter()
            .map(|ast| match ast.kind.as_generic_def() {
                Some(AstGenericDef::Re(lifetime, clauses)) => SigHrtbDebruijnDef {
                    span: lifetime.span,
                    name: lifetime.name,
                    kind: TyOrReKind::Re,
                    clauses: self.lower_clauses(clauses),
                },
                Some(AstGenericDef::Ty(ident, clauses)) => SigHrtbDebruijnDef {
                    span: ident.span.to_hashable(),
                    name: ident.text,
                    kind: TyOrReKind::Ty,
                    clauses: self.lower_clauses(clauses),
                },
                None => SigHrtbDebruijnDef {
                    span: Span::dummy(s).to_hashable(),
                    name: symbol!(s, "error"),
                    kind: TyOrReKind::Ty,
                    clauses: SigTraitClauseList {
                        span: Span::dummy(s).to_hashable(),
                        elems: ListIntern::new_empty(s),
                    },
                },
            })
            .intern_iter(s)
    }
}

// === Complete generic lowering routines === //

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn lower_type_relative_generics(
        &mut self,
        args: Option<&AstGenericParamList<'db>>,
    ) -> Option<SigGenericList<'db>> {
        let s = self.session;

        args.as_ref().map(|args| {
            let (positional, associated) = self.lower_generic_params_syntactic(&args.list);

            if let Some(associated) = associated.first() {
                Diag::span_err(
                    associated.span,
                    "method or enum variant does not have associated type constraints",
                )
                .emit();
            }

            SigGenericList {
                segment_span: args.span.to_hashable(),
                elems: ListIntern::new_slice(s, &positional),
            }
        })
    }

    pub fn lower_generics_of_entirely_positional(
        &mut self,
        owner: Obj<'db, Item<'db>>,
        binder: Obj<'db, GenericBinder<'db>>,
        segment_span: Span<'db>,
        generics: &[AstGenericParam<'db>],
    ) -> SigGenericList<'db> {
        let s = self.session;

        let (positional, associated) = self.lower_generic_params_syntactic(generics);

        let params =
            self.normalize_positional_generic_arity(binder, None, segment_span, &positional);

        if let Some(associated) = associated.first() {
            Diag::span_err(
                associated.span,
                format_args!(
                    "{} does not have any associated type constraints",
                    owner.r(s).bare_category_path(s),
                ),
            )
            .emit();
        }

        params
    }

    pub fn lower_generics_of_trait_instance_in_fn(
        &mut self,
        def: Obj<'db, TraitItem<'db>>,
        segment_span: Span<'db>,
        generics: Option<&AstGenericParamList<'db>>,
    ) -> SigGenericList<'db> {
        let s = self.session;

        let Some(generics) = generics else {
            return self.construct_trait_instance_from_positionals(
                def,
                self.synthesize_inferred_generics_for_elision(
                    *def.r(s).generics,
                    Some(*def.r(s).regular_generic_count),
                    segment_span,
                ),
            );
        };

        let (positional, associated) = self.lower_generic_params_syntactic(&generics.list);

        let params = self.normalize_positional_generic_arity(
            *def.r(s).generics,
            None,
            segment_span,
            &positional,
        );

        if let Some(associated) = associated.first() {
            Diag::span_err(associated.span, "associated types cannot be specified here").emit();
        }

        self.construct_trait_instance_from_positionals(def, params)
    }

    pub fn lower_generics_of_trait_spec_in_fn(
        &mut self,
        def: Obj<'db, TraitItem<'db>>,
        segment_span: Span<'db>,
        generics: Option<&AstGenericParamList<'db>>,
    ) -> SigTraitParamList<'db> {
        let s = self.session;

        let Some(generics) = generics else {
            return ListIntern::new_slice(
                s,
                &self.construct_trait_spec_from_positionals(
                    def,
                    self.synthesize_inferred_generics_for_elision(
                        *def.r(s).generics,
                        Some(*def.r(s).regular_generic_count),
                        segment_span,
                    ),
                ),
            );
        };

        // Lower generic parameters.
        let (positional, associated) = self.lower_generic_params_syntactic(&generics.list);

        let params = self.normalize_positional_generic_arity(
            *def.r(s).generics,
            Some(*def.r(s).regular_generic_count),
            segment_span,
            &positional,
        );
        let mut params = self.construct_trait_spec_from_positionals(def, params);

        self.lower_associated_type_generic_params(def, &mut params, &associated);

        ListIntern::new_slice(s, &params)
    }

    pub fn lower_trait_instance_of_impl_block(
        &mut self,
        for_trait: &AstTy<'db>,
        body: &AstImplLikeBody<'db>,
    ) -> Result<SigTraitInstance<'db>, ErrorGuaranteed> {
        let s = self.session;

        // Lower target item.
        let AstTyKind::Name(for_trait_path, for_trait_generics) = &for_trait.kind else {
            return Err(Diag::span_err(for_trait.span, "expected a trait, found a type").emit());
        };

        let def = self.resolve_ty_item_path_as_trait(for_trait_path)?;

        // Lower positional parameters.
        let (positional, associated) = self.lower_generic_params_syntactic(
            for_trait_generics.as_ref().map_or(&[][..], |v| &v.list),
        );

        let params = self.normalize_positional_generic_arity(
            *def.r(s).generics,
            Some(*def.r(s).regular_generic_count),
            for_trait.span,
            &positional,
        );

        if let Some(first) = associated.first() {
            Diag::span_err(
                first.span,
                "associated types must be specified in the `impl` block body",
            )
            .emit();
        }

        // Lower trait members
        let mut params = params
            .elems
            .r(s)
            .iter()
            .copied()
            .map(Some)
            .chain(iter::repeat(None))
            .take(def.r(s).generics.r(s).defs.len())
            .collect::<Vec<_>>();

        for member in &body.members {
            match &member.kind {
                AstImplLikeMemberKind::TypeEquals(name, exact_ty) => {
                    let Some(generic) = def.r(s).associated_types.get(&name.text) else {
                        Diag::span_err(name.span, "no such associated type parameter").emit();
                        continue;
                    };

                    let exact_ty = self.lower_ty(exact_ty);

                    let param = &mut params[generic.r(s).binder.idx as usize];

                    if let Some(old_param) = param {
                        Diag::span_err(name.span, "associated type specified more than once")
                            .child(LeafDiag::span_note(
                                old_param.span(s),
                                "type first specified here",
                            ))
                            .emit();
                    } else {
                        *param = Some(SigTyOrRe::Ty(exact_ty));
                    }
                }
                AstImplLikeMemberKind::TypeInherits(..)
                | AstImplLikeMemberKind::Fn(..)
                | AstImplLikeMemberKind::Error(_) => {
                    // (ignored)
                }
            }
        }

        // Ensure that all parameters are present.
        let missing_mentions = params
            .iter()
            .zip(&def.r(s).generics.r(s).defs)
            .filter_map(|(supplied, expected)| {
                if supplied.is_some() {
                    return None;
                }

                Some(expected.as_ty().unwrap().r(s).ident.text)
            })
            .collect::<Vec<_>>();

        let missing_mentions = (!missing_mentions.is_empty()).then(|| {
            Diag::span_err(
                for_trait.span,
                format_args!(
                    "missing associated type{} {}",
                    if missing_mentions.len() == 1 { "" } else { "s" },
                    format_list(
                        missing_mentions.iter().map(|v| format!("`{v}`")),
                        SimpleListFormatGlue::AND_LIST,
                    )
                ),
            )
            .emit()
        });

        Ok(SigTraitInstance {
            span: for_trait.span.to_hashable(),
            def,
            params: SigGenericList {
                segment_span: for_trait.span.to_hashable(),
                elems: params
                    .iter()
                    .map(|param| {
                        param.unwrap_or_else(|| {
                            SigTyOrRe::Ty(
                                SigTyKind::Error(missing_mentions.unwrap()).wrap(s, for_trait.span),
                            )
                        })
                    })
                    .intern_iter(s),
            },
        })
    }
}

// === Generic parameter lowering helpers === //

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct LoweredAssocConstraint<'db> {
    pub span: Span<'db>,
    pub name: Ident<'db>,
    pub param: SigTraitParam<'db>,
}

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn lower_generic_params_syntactic(
        &mut self,
        params: &[AstGenericParam<'db>],
    ) -> (Vec<SigTyOrRe<'db>>, Vec<LoweredAssocConstraint<'db>>) {
        let mut positional = Vec::<SigTyOrRe>::new();
        let mut associated = Vec::<LoweredAssocConstraint>::new();

        let mut printed_ordering_err = false;
        let mut check_ordering =
            |positional_span: Span<'db>, associated: &[LoweredAssocConstraint<'db>]| {
                if !printed_ordering_err && let Some(associated) = associated.first() {
                    Diag::anon_err("generic arguments must come before the first constraint")
                        .primary(positional_span, "generic argument")
                        .primary(associated.span, "constraint")
                        .emit();

                    printed_ordering_err = true;
                }
            };

        let mut mentioned_associations = FastHashMap::<Symbol, Span>::default();
        let mut check_mention = |name: Ident<'db>| -> bool {
            match mentioned_associations.entry(name.text) {
                hash_map::Entry::Vacant(entry) => {
                    entry.insert(name.span);
                    true
                }
                hash_map::Entry::Occupied(entry) => {
                    Diag::anon_err("associated constraint specified more than once")
                        .primary(name.span, "redundant specification")
                        .secondary(*entry.get(), "first specification")
                        .emit();
                    false
                }
            }
        };

        for ast_param in params {
            match &ast_param.kind {
                AstGenericParamKind::PositionalTy(ty) => {
                    check_ordering(ty.span, &associated);

                    positional.push(SigTyOrRe::Ty(self.lower_ty(ty)));
                }
                AstGenericParamKind::PositionalRe(re) => {
                    check_ordering(re.span.inner(), &associated);

                    positional.push(SigTyOrRe::Re(self.lower_re(re)));
                }
                AstGenericParamKind::InheritTy(name, clauses) => {
                    let param = SigTraitParamKind::Unspecified(self.lower_clauses(Some(clauses)))
                        .wrap(clauses.span);

                    if check_mention(*name) {
                        associated.push(LoweredAssocConstraint {
                            span: ast_param.span,
                            name: *name,
                            param,
                        });
                    }
                }
                AstGenericParamKind::TyEquals(name, equals) => {
                    let param = SigTraitParamKind::Equals(SigTyOrRe::Ty(self.lower_ty(equals)))
                        .wrap(equals.span);

                    if check_mention(*name) {
                        associated.push(LoweredAssocConstraint {
                            span: ast_param.span,
                            name: *name,
                            param,
                        });
                    }
                }
                AstGenericParamKind::InheritRe(_, _) => {
                    Diag::span_err(
                        ast_param.span,
                        "existential generic constraints are not supported",
                    )
                    .emit();
                }
            }
        }

        (positional, associated)
    }

    pub fn normalize_positional_generic_arity(
        &mut self,
        binder: Obj<'db, GenericBinder<'db>>,
        binder_len_override: Option<u32>,
        segment_span: Span<'db>,
        orig_params: &[SigTyOrRe<'db>],
    ) -> SigGenericList<'db> {
        normalize_positional_generic_arity(
            self.session,
            binder,
            binder_len_override,
            segment_span,
            orig_params,
        )
    }

    pub fn synthesize_inferred_generics_for_elision(
        &self,
        binder: Obj<'db, GenericBinder<'db>>,
        binder_len_override: Option<u32>,
        segment_span: Span<'db>,
    ) -> SigGenericList<'db> {
        let s = self.session;

        let binder_len = binder_len_override.map_or(binder.r(s).defs.len(), |v| v as usize);

        SigGenericList {
            segment_span: segment_span.to_hashable(),
            elems: binder.r(s).defs[..binder_len]
                .iter()
                .map(|expected| match expected {
                    AnyGeneric::Re(_) => SigTyOrRe::Re(SigReKind::Infer.wrap(segment_span)),
                    AnyGeneric::Ty(_) => SigTyOrRe::Ty(SigTyKind::Infer.wrap(s, segment_span)),
                })
                .intern_iter(s),
        }
    }

    pub fn construct_trait_spec_from_positionals(
        &mut self,
        def: Obj<'db, TraitItem<'db>>,
        params: SigGenericList<'db>,
    ) -> Vec<SigTraitParam<'db>> {
        let s = self.session;

        debug_assert_eq!(
            *def.r(s).regular_generic_count as usize,
            params.elems.r(s).len()
        );

        params
            .elems
            .r(s)
            .iter()
            .map(|&ty_or_re| SigTraitParamKind::Equals(ty_or_re).wrap(ty_or_re.span(s)))
            .chain(iter::repeat(
                SigTraitParamKind::Unspecified(SigTraitClauseList {
                    span: Span::dummy(s).to_hashable(),
                    elems: ListIntern::new_empty(s),
                })
                .wrap(params.segment_span.inner()),
            ))
            .take(def.r(s).generics.r(s).defs.len())
            .collect::<Vec<_>>()
    }

    pub fn construct_trait_instance_from_positionals(
        &mut self,
        def: Obj<'db, TraitItem<'db>>,
        params: SigGenericList<'db>,
    ) -> SigGenericList<'db> {
        let s = self.session;

        debug_assert_eq!(
            *def.r(s).regular_generic_count as usize,
            params.elems.r(s).len()
        );

        SigGenericList {
            segment_span: params.segment_span,
            elems: params
                .elems
                .r(s)
                .iter()
                .copied()
                .chain(iter::repeat(SigTyOrRe::Ty(
                    SigTyKind::Infer.wrap(s, params.segment_span.inner()),
                )))
                .take(def.r(s).generics.r(s).defs.len())
                .intern_iter(s),
        }
    }

    pub fn lower_associated_type_generic_params(
        &mut self,
        def: Obj<'db, TraitItem<'db>>,
        params: &mut [SigTraitParam<'db>],
        associated: &[LoweredAssocConstraint<'db>],
    ) {
        let s = self.session;

        for associated in associated {
            let Some(generic) = def.r(s).associated_types.get(&associated.name.text) else {
                Diag::span_err(
                    associated.name.span,
                    format_args!(
                        "{} does not have associated type `{}`",
                        def.r(s).item.r(s).bare_category_path(s),
                        associated.name.text,
                    ),
                )
                .emit();

                continue;
            };

            let idx = generic.r(s).binder.idx as usize;

            params[idx] = associated.param;
        }
    }
}

// === Cross-phase === //

pub fn normalize_positional_generic_arity<'db>(
    s: &'db Session,
    binder: Obj<'db, GenericBinder<'db>>,
    binder_len_override: Option<u32>,
    segment_span: Span<'db>,
    orig_params: &[SigTyOrRe<'db>],
) -> SigGenericList<'db> {
    let binder_len = binder_len_override.map_or(binder.r(s).defs.len(), |v| v as usize);

    let mut errored_out_missing = None;

    let resolved_params = binder.r(s).defs[..binder_len]
        .iter()
        .zip(orig_params.iter().map(Some).chain(iter::repeat(None)))
        .map(|(expected, actual)| {
            let actual_span = actual.map_or(segment_span, |v| {
                v.span(s).fallback_if_dummy(s, segment_span)
            });

            let para_or_err = 'para_or_err: {
                let Some(&actual) = actual else {
                    break 'para_or_err Err(*errored_out_missing.get_or_insert_with(|| {
                        Diag::span_err(segment_span, "missing generic parameters")
                            .child(LeafDiag::new(
                                Level::Note,
                                format_args!(
                                    "expected {} generic parameter{} but got {}",
                                    binder_len,
                                    if binder_len == 1 { "" } else { "s" },
                                    orig_params.len(),
                                ),
                            ))
                            .emit()
                    }));
                };

                match (actual, expected) {
                    (SigTyOrRe::Ty(_), AnyGeneric::Ty(_)) => Ok(actual),
                    (SigTyOrRe::Re(_), AnyGeneric::Re(_)) => Ok(actual),
                    (_, AnyGeneric::Ty(_)) => Err(Diag::span_err(
                        actual_span,
                        "expected a type but got a lifetime",
                    )
                    .emit()),
                    (_, AnyGeneric::Re(_)) => Err(Diag::span_err(
                        actual_span,
                        "expected a lifetime but got a type",
                    )
                    .emit()),
                }
            };

            para_or_err.unwrap_or_else(|err| match expected {
                AnyGeneric::Re(_) => SigTyOrRe::Re(SigReKind::Error(err).wrap(actual_span)),
                AnyGeneric::Ty(_) => SigTyOrRe::Ty(SigTyKind::Error(err).wrap(s, actual_span)),
            })
        })
        .collect::<Vec<_>>();

    if orig_params.len() > binder_len {
        Diag::span_err(
            orig_params[binder_len].span(s),
            "too many generic parameters",
        )
        .child(LeafDiag::new(
            Level::Note,
            format_args!(
                "expected {} generic parameter{} but got {}",
                binder_len,
                if binder_len == 1 { "" } else { "s" },
                orig_params.len(),
            ),
        ))
        .emit();
    }

    SigGenericList {
        segment_span: segment_span.to_hashable(),
        elems: ListIntern::new_slice(s, &resolved_params),
    }
}
