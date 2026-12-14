use crate::{
    base::{Diag, Span},
    semantic::{
        infer::{ClauseCx, ClausePrettyFmtOpts},
        syntax::{
            AdtInstance, FnInstance, FnInstanceInner, FnOwner, HrtbBinder, HrtbDebruijnDef,
            HrtbDebruijnDefList, HrtbProjection, Re, RelationMode, SigAdtInstance, SigFnInstance,
            SigFnOwner, SigGenericList, SigHrtbBinder, SigHrtbDebruijnDef, SigHrtbDebruijnDefList,
            SigProjectType, SigRe, SigReKind, SigTraitClause, SigTraitClauseKind,
            SigTraitClauseList, SigTraitParam, SigTraitParamKind, SigTraitParamList, SigTraitSpec,
            SigTy, SigTyInner, SigTyKind, SigTyList, SigTyOrRe, SigTyOrReList, TraitClause,
            TraitClauseList, TraitParam, TraitParamList, TraitSpec, Ty, TyKind, TyList, TyOrRe,
            TyOrReList, UniversalReVarSourceInfo, UniversalTy, UniversalTyProjInner,
            UniversalTyRootSourceInfo,
        },
    },
    utils::salsa::{ListIntern as _, ValueIntern as _, ValueInternExt as _},
};
use balsa::{ObjBuilder, ObjIterExt, ObjPointee as _, ObjPtrIterExt};

impl<'db, 'a> ClauseCx<'db, 'a> {
    pub fn exporter<'e>(
        &'e mut self,
        builder: &'e ObjBuilder<'db>,
        span: Span<'db>,
    ) -> SigExporter<'db, '_, 'a> {
        SigExporter {
            ccx: self,
            builder,
            span,
        }
    }

    pub fn export<T: SigExportable<'db, 'a>>(
        &mut self,
        builder: &ObjBuilder<'db>,
        span: Span<'db>,
        val: T,
    ) -> T::Output {
        self.exporter(builder, span).export(val)
    }
}

pub trait SigExportable<'db, 'a>: Sized {
    type Output;

    fn export(me: Self, exporter: &mut SigExporter<'db, '_, 'a>) -> Self::Output;
}

macro_rules! impl_sig_exportable {
    ( $( $method:ident: $src:ty => $dest:ty; )* ) => {$(
        impl<'db, 'a> SigExportable<'db, 'a> for $src {
            type Output = $dest;

            fn export(
                me: Self,
                exporter: &mut SigExporter<'db, '_, 'a>,
            ) -> Self::Output {
                exporter.$method(me)
            }
        }
    )*};
}

impl_sig_exportable! {
    export_ty_list: TyList<'db> => SigTyList<'db>;
    export_ty_or_re_list: TyOrReList<'db> => SigTyOrReList<'db>;
    export_ty_or_re: TyOrRe<'db> => SigTyOrRe<'db>;
    export_re: Re => SigRe<'db>;
    export_ty: Ty<'db> => SigTy<'db>;
    export_adt: AdtInstance<'db> => SigAdtInstance<'db>;
    export_fn_instance: FnInstance<'db> => SigFnInstance<'db>;
    export_fn_owner: FnOwner<'db> => SigFnOwner<'db>;
    export_hrtb_projection: HrtbProjection<'db> => SigProjectType<'db>;
    export_trait_clause_list: TraitClauseList<'db> => SigTraitClauseList<'db>;
    export_trait_clause: TraitClause<'db> => SigTraitClause<'db>;
    export_hrtb_binder: HrtbBinder<'db> => SigHrtbBinder<'db>;
    export_hrtb_debruijn_def_list: HrtbDebruijnDefList<'db> => SigHrtbDebruijnDefList<'db>;
    export_hrtb_debruijn_def: HrtbDebruijnDef<'db> => SigHrtbDebruijnDef<'db>;
    export_trait_spec: TraitSpec<'db> => SigTraitSpec<'db>;
    export_trait_param_list: TraitParamList<'db> => SigTraitParamList<'db>;
    export_trait_param: TraitParam<'db> => SigTraitParam<'db>;
    export_universal_ty: UniversalTy<'db> => SigTy<'db>;
}

pub struct SigExporter<'db, 'a, 'b> {
    pub ccx: &'a mut ClauseCx<'db, 'b>,
    pub builder: &'a ObjBuilder<'db>,
    pub span: Span<'db>,
}

impl<'db, 'a, 'b> SigExporter<'db, 'a, 'b> {
    pub fn export<T: SigExportable<'db, 'b>>(&mut self, val: T) -> T::Output {
        T::export(val, self)
    }

    pub fn export_ty_list(&mut self, list: TyList<'db>) -> SigTyList<'db> {
        let s = self.ccx.session();
        let builder = self.builder;

        list.r(s)
            .iter()
            .map(|&ty| self.export_ty(ty))
            .alloc_ptr_objs(builder)
    }

    pub fn export_ty_or_re_list(&mut self, list: TyOrReList<'db>) -> SigTyOrReList<'db> {
        let s = self.ccx.session();
        let builder = self.builder;

        list.r(s)
            .iter()
            .map(|&term| self.export_ty_or_re(term))
            .alloc_objs(builder)
    }

    pub fn export_ty_or_re(&mut self, term: TyOrRe<'db>) -> SigTyOrRe<'db> {
        match term {
            TyOrRe::Re(re) => SigTyOrRe::Re(self.export_re(re)),
            TyOrRe::Ty(ty) => SigTyOrRe::Ty(self.export_ty(ty)),
        }
    }

    pub fn export_re(&mut self, re: Re) -> SigRe<'db> {
        let kind = match re {
            Re::Gc => SigReKind::Gc,
            Re::HrtbVar(debruijn) => SigReKind::HrtbVar(debruijn),
            Re::InferVar(_) => SigReKind::Infer,
            Re::UniversalVar(var) => match self.ccx.lookup_universal_re_src_info(var) {
                UniversalReVarSourceInfo::Root(generic) => SigReKind::Generic(generic),
                UniversalReVarSourceInfo::UniversalTyRepr(_)
                | UniversalReVarSourceInfo::InstantiatedHrtbVar
                | UniversalReVarSourceInfo::HrtbWf { .. }
                | UniversalReVarSourceInfo::MirPlace(_)
                | UniversalReVarSourceInfo::UnitTest(_) => {
                    unreachable!()
                }
            },
            Re::Error(error) => SigReKind::Error(error),
        };

        SigRe {
            span: self.span.to_hashable(),
            kind,
        }
    }

    pub fn export_ty(&mut self, ty: Ty<'db>) -> SigTy<'db> {
        let s = self.ccx.session();

        let ty = self.ccx.peel_ty_infer_var_without_poll(ty);

        let kind = match *ty.r(s) {
            TyKind::Simple(kind) => SigTyKind::Simple(kind),
            TyKind::Reference(re, muta, pointee) => {
                SigTyKind::Reference(self.export_re(re), muta, self.export_ty(pointee))
            }
            TyKind::Adt(adt) => SigTyKind::Adt(self.export_adt(adt)),
            TyKind::Trait(re, muta, clauses) => SigTyKind::Trait(
                self.export_re(re),
                muta,
                self.export_trait_clause_list(clauses),
            ),
            TyKind::Tuple(types) => SigTyKind::Tuple(self.export_ty_list(types)),
            TyKind::FnDef(def) => SigTyKind::FnDef(self.export_fn_instance(def)),
            TyKind::HrtbVar(idx) => SigTyKind::HrtbVar(idx),
            TyKind::HrtbProjection(proj) => SigTyKind::Project(self.export_hrtb_projection(proj)),
            TyKind::InferVar(var) => {
                let err = Diag::span_err(self.span, "type hints required for this type").emit();

                self.ccx
                    .unify_ty_and_ty(
                        RelationMode::Equate,
                        TyKind::InferVar(var).intern(s),
                        TyKind::Error(err).intern(s),
                    )
                    .unwrap()
                    .report_never();

                SigTyKind::Error(err)
            }
            TyKind::Universal(universal) => return self.export_universal_ty(universal),
            TyKind::Error(error) => SigTyKind::Error(error),
        };

        SigTyInner {
            span: self.span.to_hashable(),
            kind,
        }
        .alloc_obj(self.builder)
    }

    pub fn export_adt(&mut self, adt: AdtInstance<'db>) -> SigAdtInstance<'db> {
        let AdtInstance { def, params } = adt;

        SigAdtInstance {
            def,
            params: SigGenericList {
                segment_span: self.span.to_hashable(),
                elems: self.export_ty_or_re_list(params),
            },
        }
    }

    pub fn export_fn_instance(&mut self, instance: FnInstance<'db>) -> SigFnInstance<'db> {
        let s = self.ccx.session();

        let FnInstanceInner { owner, early_args } = *instance.r(s);

        let owner = self.export_fn_owner(owner);
        let early_args = early_args.map(|early_args| SigGenericList {
            segment_span: self.span.to_hashable(),
            elems: self.export_ty_or_re_list(early_args),
        });

        SigFnInstance {
            span: self.span.to_hashable(),
            owner,
            early_args,
        }
    }

    pub fn export_fn_owner(&mut self, owner: FnOwner<'db>) -> SigFnOwner<'db> {
        match owner {
            FnOwner::Item(def) => SigFnOwner::Item(def),
            FnOwner::Trait {
                instance,
                self_ty,
                method_idx,
            } => SigFnOwner::Trait {
                instance: self.export_trait_spec(instance),
                self_ty: self.export_ty(self_ty),
                method_idx,
            },
            FnOwner::Inherent {
                self_ty,
                block,
                method_idx,
            } => SigFnOwner::Inherent {
                self_ty: self.export_ty(self_ty),
                block,
                method_idx,
            },
            FnOwner::AdtCtor(def) => SigFnOwner::AdtCtor(def),
        }
    }

    pub fn export_hrtb_projection(&mut self, proj: HrtbProjection<'db>) -> SigProjectType<'db> {
        let HrtbProjection {
            target,
            spec,
            assoc_idx,
        } = proj;

        SigProjectType {
            target: self.export_ty(target),
            spec: self.export_trait_spec(spec),
            assoc_span: self.span.to_hashable(),
            assoc_idx,
        }
    }

    pub fn export_trait_clause_list(
        &mut self,
        clauses: TraitClauseList<'db>,
    ) -> SigTraitClauseList<'db> {
        let s = self.ccx.session();
        let builder = self.builder;

        SigTraitClauseList {
            span: self.span.to_hashable(),
            elems: clauses
                .r(s)
                .iter()
                .map(|&clause| self.export_trait_clause(clause))
                .alloc_objs(builder),
        }
    }

    pub fn export_trait_clause(&mut self, clause: TraitClause<'db>) -> SigTraitClause<'db> {
        let kind = match clause {
            TraitClause::Outlives(dir, other) => {
                SigTraitClauseKind::Outlives(dir, self.export_ty_or_re(other))
            }
            TraitClause::Trait(binder) => {
                SigTraitClauseKind::Trait(self.export_hrtb_binder(binder))
            }
        };

        SigTraitClause {
            span: self.span.to_hashable(),
            kind,
        }
    }

    pub fn export_hrtb_binder(&mut self, binder: HrtbBinder<'db>) -> SigHrtbBinder<'db> {
        let HrtbBinder { defs, inner } = binder;

        SigHrtbBinder {
            defs_span: self.span.to_hashable(),
            defs: self.export_hrtb_debruijn_def_list(defs),
            inner: self.export_trait_spec(inner),
        }
    }

    pub fn export_hrtb_debruijn_def_list(
        &mut self,
        defs: HrtbDebruijnDefList<'db>,
    ) -> SigHrtbDebruijnDefList<'db> {
        let s = self.ccx.session();
        let builder = self.builder;

        defs.r(s)
            .iter()
            .map(|&def| self.export_hrtb_debruijn_def(def))
            .alloc_objs(builder)
    }

    pub fn export_hrtb_debruijn_def(
        &mut self,
        def: HrtbDebruijnDef<'db>,
    ) -> SigHrtbDebruijnDef<'db> {
        let HrtbDebruijnDef {
            span: _,
            name,
            kind,
            clauses,
        } = def;

        SigHrtbDebruijnDef {
            span: self.span.to_hashable(),
            name,
            kind,
            clauses: self.export_trait_clause_list(clauses),
        }
    }

    pub fn export_trait_spec(&mut self, spec: TraitSpec<'db>) -> SigTraitSpec<'db> {
        let TraitSpec { def, params } = spec;

        SigTraitSpec {
            span: self.span.to_hashable(),
            def,
            params: self.export_trait_param_list(params),
        }
    }

    pub fn export_trait_param_list(
        &mut self,
        params: TraitParamList<'db>,
    ) -> SigTraitParamList<'db> {
        let s = self.ccx.session();
        let builder = self.builder;

        params
            .r(s)
            .iter()
            .map(|&param| self.export_trait_param(param))
            .alloc_objs(builder)
    }

    pub fn export_trait_param(&mut self, param: TraitParam<'db>) -> SigTraitParam<'db> {
        let kind = match param {
            TraitParam::Equals(term) => SigTraitParamKind::Equals(self.export_ty_or_re(term)),
            TraitParam::Unspecified(clauses) => {
                SigTraitParamKind::Unspecified(self.export_trait_clause_list(clauses))
            }
        };

        SigTraitParam {
            span: self.span.to_hashable(),
            kind,
        }
    }

    pub fn export_universal_ty(&mut self, universal: UniversalTy<'db>) -> SigTy<'db> {
        let s = self.ccx.session();

        let kind = match universal {
            UniversalTy::Root(root) => match self.ccx.lookup_universal_ty_root_src_info(root) {
                UniversalTyRootSourceInfo::Root(generic) => SigTyKind::Generic(generic),
                UniversalTyRootSourceInfo::UsedDyn { span: _, site } => SigTyKind::UsedDyn(site),
                UniversalTyRootSourceInfo::WfTraitSelf => SigTyKind::SelfTy,
                UniversalTyRootSourceInfo::InstantiatedHrtb(_)
                | UniversalTyRootSourceInfo::WfReflexive { .. }
                | UniversalTyRootSourceInfo::WfHrtbUniversal { .. } => {
                    unreachable!(
                        "unexpected universal type `{}`",
                        self.ccx
                            .pretty(ClausePrettyFmtOpts::default())
                            .wrap(universal)
                    )
                }
            },
            UniversalTy::Projection(proj) => {
                let UniversalTyProjInner {
                    target,
                    as_spec,
                    assoc_idx,
                    cache_idx: _,
                } = *proj.r(s);

                SigTyKind::Project(SigProjectType {
                    target: self.export_universal_ty(target),
                    spec: self.export_trait_spec(as_spec),
                    assoc_span: self.span.to_hashable(),
                    assoc_idx,
                })
            }
        };

        SigTyInner {
            span: self.span.to_hashable(),
            kind,
        }
        .alloc_obj(self.builder)
    }
}
