use crate::{
    base::Span,
    semantic::{
        infer::{
            ClauseFuelKillId, ClauseImportEnv, ClausePrettyFmtCx, ElaboratedClause, HrtbUniverse,
            UniversalElaboration,
        },
        syntax::{
            FnInstance, GenericBinder, HrtbBinder, ImplItem, InferTyVar, MirSourceInfo, Re,
            RelationMode, SigGenericList, SigHrtbBinder, SigProjectType, SigTraitSpec, SigTy,
            SimpleTySet, TraitClauseList, TraitItem, TraitParam, TraitSpec, Ty, TyOrReList,
            UniversalReVar, UniversalTy,
        },
    },
    utils::{
        format::{DebugTree, SimpleListFormatGlue, format_list},
        salsa::{ListIntern as _, ValueIntern as _},
    },
};
use balsa::Obj;
use smallvec::SmallVec;

// === ToDebugTree === //

pub trait ToDebugTree<'db>: Sized {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree;
}

impl<'db, T: ToDebugTree<'db>> ToDebugTree<'db> for Vec<T> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new().with_sublists(self.iter().map(|v| v.to_debug_tree(pretty)))
    }
}

// === Spanned === //

#[derive(Debug, Clone)]
pub struct SpannedError<'db, T>(pub Span<'db>, pub T);

impl<'db, T: ToDebugTree<'db>> ToDebugTree<'db> for SpannedError<'db, T> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        let s = pretty.session();

        DebugTree::new()
            .with_prose(format!("span: {}", self.0.undurable(s)))
            .with_flat_sublist(self.1.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub struct MirSpannedError<'db, T>(pub MirSourceInfo<'db>, pub T);

impl<'db, T: ToDebugTree<'db>> ToDebugTree<'db> for MirSpannedError<'db, T> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose(format!("source info: {:?}", self.0))
            .with_flat_sublist(self.1.to_debug_tree(pretty))
    }
}

// === NotCoveredError === //

#[derive(Debug, Clone)]
pub struct NotCoveredError<'db> {
    pub missing_mentions: Vec<UniversalTy<'db>>,
    pub in_trait: Option<TraitSpec<'db>>,
    pub in_type: Option<Ty<'db>>,
}

impl<'db> ToDebugTree<'db> for NotCoveredError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("missing coverings")
            .with(|cx| {
                let Some(in_trait) = self.in_trait else {
                    return;
                };

                cx.push_prose(format!("in {}", pretty.wrap(in_trait)));
            })
            .with(|cx| {
                let Some(in_type) = self.in_type else {
                    return;
                };

                cx.push_prose(format!("in {}", pretty.wrap(in_type)));
            })
            .with_prose("of...")
            .with_sublists(
                self.missing_mentions
                    .iter()
                    .map(|var| DebugTree::new().with_prose(format!("{}", pretty.wrap(var)))),
            )
    }
}

// === TraitImplError === //

#[derive(Debug, Clone)]
pub enum TraitClauseError<'db> {
    Outlives(GeneralOutlivesError<'db>),
    Trait(UninstantiatedTraitImplError<'db>),
}

impl<'db> ToDebugTree<'db> for TraitClauseError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            TraitClauseError::Outlives(error) => error.to_debug_tree(pretty),
            TraitClauseError::Trait(error) => error.to_debug_tree(pretty),
        }
    }
}

#[derive(Debug, Clone)]
pub struct UninstantiatedTraitImplError<'db> {
    pub lhs: Ty<'db>,
    pub rhs: HrtbBinder<'db>,
    pub rhs_instantiated: TraitSpec<'db>,
    pub spec_not_met: Option<InstantiatedTraitImplError<'db>>,
    pub rhs_hrtb_error: Option<InstantiateHrtbUniversalError<'db>>,
}

impl<'db> ToDebugTree<'db> for UninstantiatedTraitImplError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("uninstantiated trait not implemented")
            .with_prose(format!("LHS: {}", pretty.wrap(self.lhs)))
            .with_prose(format!("RHS: {}", pretty.wrap(self.rhs)))
            .with_prose(format!(
                "RHS instance: {}",
                pretty.wrap(self.rhs_instantiated)
            ))
            .with(|cx| {
                let Some(spec_not_met) = &self.spec_not_met else {
                    return;
                };

                cx.push_prose("spec not met:");
                cx.push_sublist(spec_not_met.to_debug_tree(pretty));
            })
            .with(|cx| {
                let Some(rhs_hrtb_error) = &self.rhs_hrtb_error else {
                    return;
                };

                cx.push_prose("RHS HRTB error:");
                cx.push_sublist(rhs_hrtb_error.to_debug_tree(pretty));
            })
    }
}

#[derive(Debug, Clone)]
pub struct InstantiatedTraitImplError<'db> {
    pub lhs: Ty<'db>,
    pub lhs_elab: Option<UniversalElaboration<'db>>,
    pub rhs: TraitSpec<'db>,
    pub kind: InstantiatedTraitImplErrorKind<'db>,
}

impl<'db> ToDebugTree<'db> for InstantiatedTraitImplError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("instantiated trait not implemented")
            .with_prose(format!("LHS: {}", pretty.wrap(self.lhs)))
            .with(|cx| {
                let Some(lhs_elab) = &self.lhs_elab else {
                    return;
                };

                cx.push_prose("LHS elaboration:");
                cx.push_sublist(lhs_elab.to_debug_tree(pretty));
            })
            .with_prose(format!("RHS: {}", pretty.wrap(self.rhs)))
            .with_sublist(self.kind.to_debug_tree(pretty))
    }
}

impl<'db> ToDebugTree<'db> for UniversalElaboration<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("clauses:")
            .with_sublist(self.elaborated_clauses.to_debug_tree(pretty))
    }
}

impl<'db> ToDebugTree<'db> for ElaboratedClause<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            ElaboratedClause::NotReady {
                instantiated,
                late_assoc_params: _,
            } => DebugTree::new()
                .with_prose("not ready")
                .with_prose(format!("instantiated: {}", pretty.wrap(instantiated))),
            ElaboratedClause::Ready(binder) => DebugTree::new()
                .with_prose("ready")
                .with_prose(format!("binder: {}", pretty.wrap(binder))),
        }
    }
}

#[derive(Debug, Clone)]
pub enum InstantiatedTraitImplErrorKind<'db> {
    RecursionLimit,
    NoSuitableImpl,
    CannotProgress(ObligationNotReady<'db>),
    InherentUnsatisfied(InherentImplUnsatisfiedError<'db>),
    ImplBlockUnsatisfied(BlockImplUnsatisfiedError<'db>),
    FnDefImplUnsatisfied(FnImplUnsatisfiedError<'db>),
}

impl<'db> ToDebugTree<'db> for InstantiatedTraitImplErrorKind<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            InstantiatedTraitImplErrorKind::RecursionLimit => {
                DebugTree::new().with_prose("recursion limit met")
            }
            InstantiatedTraitImplErrorKind::NoSuitableImpl => {
                DebugTree::new().with_prose("no suitable impl met")
            }
            InstantiatedTraitImplErrorKind::CannotProgress(error) => error.to_debug_tree(pretty),
            InstantiatedTraitImplErrorKind::InherentUnsatisfied(error) => {
                error.to_debug_tree(pretty)
            }
            InstantiatedTraitImplErrorKind::ImplBlockUnsatisfied(error) => {
                error.to_debug_tree(pretty)
            }
            InstantiatedTraitImplErrorKind::FnDefImplUnsatisfied(error) => {
                error.to_debug_tree(pretty)
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct InherentImplUnsatisfiedError<'db> {
    pub lhs: HrtbBinder<'db>,
    pub rhs: TraitSpec<'db>,
    pub lhs_instantiated: TraitSpec<'db>,
    pub lhs_instantiate_error: Option<InstantiateHrtbInferError<'db>>,
    pub culprits: Vec<InherentImplErrorImplCulprit<'db>>,
}

impl<'db> ToDebugTree<'db> for InherentImplUnsatisfiedError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("inherent unsatisfied")
            .with_prose(format!("LHS: {}", pretty.wrap(self.lhs)))
            .with_prose(format!("RHS: {}", pretty.wrap(self.rhs)))
            .with_prose(format!(
                "LHS instantiated: {}",
                pretty.wrap(self.lhs_instantiated)
            ))
            .with(|cx| {
                let Some(lhs_instantiate_error) = &self.lhs_instantiate_error else {
                    return;
                };

                cx.push_prose("LHS instantiate error:");
                cx.push_sublist(lhs_instantiate_error.to_debug_tree(pretty));
            })
            .with(|cx| {
                if self.culprits.is_empty() {
                    return;
                }

                cx.push_prose("Culprits:");
                cx.push_sublist(self.culprits.to_debug_tree(pretty));
            })
    }
}

#[derive(Debug, Clone)]
pub enum InherentImplErrorImplCulprit<'db> {
    RegionEquate(u32, ReAndReUnifyError),
    TyEquateRegion(u32, TyAndTyRegionUnifyError<'db>),
    TyEquate(u32, TyAndTyUnifyError<'db>),
    RegionMeets(u32, Vec<GeneralOutlivesError<'db>>),
    TyMeets(u32, Vec<TraitClauseError<'db>>),
}

impl<'db> ToDebugTree<'db> for InherentImplErrorImplCulprit<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            InherentImplErrorImplCulprit::RegionEquate(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
            InherentImplErrorImplCulprit::TyEquateRegion(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
            InherentImplErrorImplCulprit::TyEquate(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
            InherentImplErrorImplCulprit::RegionMeets(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
            InherentImplErrorImplCulprit::TyMeets(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
        }
    }
}

#[derive(Debug, Clone)]
pub struct BlockImplUnsatisfiedError<'db> {
    pub block: Obj<'db, ImplItem<'db>>,
    pub culprits: Vec<BlockImplUnsatisfiedErrorCulprit<'db>>,
}

impl<'db> ToDebugTree<'db> for BlockImplUnsatisfiedError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        let s = pretty.session();

        DebugTree::new()
            .with_prose("block impl unsatisfied")
            .with_prose(format!(
                "block: {}",
                self.block.r(s).target.r(s).span.inner().undurable(s),
            ))
            .with_sublist(self.culprits.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum BlockImplUnsatisfiedErrorCulprit<'db> {
    BlockUnsatisfied(Box<ImplBlockSatisfyError<'db>>),
    SelfTyUnify(Box<TyAndTyRegionUnifyError<'db>>),
    GenericReUnify(u32, Box<ReAndReUnifyError>),
    GenericTyUnify(u32, Box<TyAndTyRegionUnifyError<'db>>),
    AssocTyUnify(u32, Box<TyAndTyUnifyError<'db>>),
    AssocSpecMet(u32, Box<Vec<TraitClauseError<'db>>>),
}

impl<'db> ToDebugTree<'db> for BlockImplUnsatisfiedErrorCulprit<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            BlockImplUnsatisfiedErrorCulprit::BlockUnsatisfied(error) => {
                error.to_debug_tree(pretty)
            }
            BlockImplUnsatisfiedErrorCulprit::SelfTyUnify(error) => error.to_debug_tree(pretty),
            BlockImplUnsatisfiedErrorCulprit::GenericReUnify(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
            BlockImplUnsatisfiedErrorCulprit::GenericTyUnify(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
            BlockImplUnsatisfiedErrorCulprit::AssocTyUnify(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
            BlockImplUnsatisfiedErrorCulprit::AssocSpecMet(idx, error) => DebugTree::new()
                .with_prose(format!("idx: {idx}"))
                .with_sublist(error.to_debug_tree(pretty)),
        }
    }
}

#[derive(Debug, Clone)]
pub struct FnImplUnsatisfiedError<'db> {
    pub resolve_fn: Option<Box<FnInstanceResolutionError<'db>>>,
    pub unify_args: Option<Box<TyAndTyRegionUnifyError<'db>>>,
    pub unify_output: Option<Box<TyAndTyRegionUnifyError<'db>>>,
}

impl<'db> ToDebugTree<'db> for FnImplUnsatisfiedError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("fn impl unsatisfied")
            .with(|cx| {
                let Some(resolve_fn) = &self.resolve_fn else {
                    return;
                };

                cx.push_prose("resolve fn:");
                cx.push_sublist(resolve_fn.to_debug_tree(pretty));
            })
            .with(|cx| {
                let Some(unify_args) = &self.unify_args else {
                    return;
                };

                cx.push_prose("unify args:");
                cx.push_sublist(unify_args.to_debug_tree(pretty));
            })
            .with(|cx| {
                let Some(unify_output) = &self.unify_output else {
                    return;
                };

                cx.push_prose("unify output:");
                cx.push_sublist(unify_output.to_debug_tree(pretty));
            })
    }
}

// === Outlives Error === //

#[derive(Debug, Clone)]
pub struct GeneralOutlivesError<'db> {
    pub lhs: TyOrReList<'db>,
    pub rhs: TyOrReList<'db>,
    pub mode: RelationMode,
    pub error: GeneralOutlivesErrorKind<'db>,
}

impl<'db> ToDebugTree<'db> for GeneralOutlivesError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        let s = pretty.session();

        DebugTree::new()
            .with_prose("general outlives error")
            .with_prose(format!(
                "LHS: {}",
                format_list(
                    self.lhs.r(s).iter().map(|v| pretty.wrap(v)),
                    SimpleListFormatGlue::PLUS_LIST
                )
            ))
            .with_prose(format!(
                "RHS: {}",
                format_list(
                    self.rhs.r(s).iter().map(|v| pretty.wrap(v)),
                    SimpleListFormatGlue::PLUS_LIST
                )
            ))
            .with_prose(format!("Error:"))
            .with_sublist(self.error.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum GeneralOutlivesErrorKind<'db> {
    NotReady(ObligationNotReady<'db>),
    Unify(ReAndReUnifyError),
}

impl<'db> ToDebugTree<'db> for GeneralOutlivesErrorKind<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            GeneralOutlivesErrorKind::NotReady(err) => err.to_debug_tree(pretty),
            GeneralOutlivesErrorKind::Unify(err) => err.to_debug_tree(pretty),
        }
    }
}

// === Import errors === //

#[derive(Debug, Clone)]
pub enum ImportError<'db> {
    Projection {
        ty: SigProjectType<'db>,
        error: Box<TraitSpecResolutionError<'db>>,
    },
    TraitFnOwner {
        instance: TraitSpec<'db>,
        self_ty: Ty<'db>,
        method_idx: u32,
        error: Box<TraitSpecResolutionError<'db>>,
    },
    InherentBlockEnv {
        self_ty: Ty<'db>,
        block: Obj<'db, ImplItem<'db>>,
        method_idx: u32,
        error: Box<InherentImplBlockSatisfyError<'db>>,
    },
    NoReflexiveImpl {
        span: Span<'db>,
        error: Box<TraitSpecResolutionError<'db>>,
    },
    BadRefPointee {
        ty: SigTy<'db>,
        error: Box<GeneralOutlivesError<'db>>,
    },
    BadGenerics {
        binder: Obj<'db, GenericBinder<'db>>,
        env: ClauseImportEnv<'db>,
        args: SigGenericList<'db>,
        error: Box<BinderParamWfBinderError<'db>>,
    },
    BadTraitSpec {
        spec: SigTraitSpec<'db>,
        error: Box<BinderParamWfBinderError<'db>>,
    },
    HrtbNotCovered {
        binder: SigHrtbBinder<'db>,
        error: Box<NotCoveredError<'db>>,
    },
}

impl<'db> ToDebugTree<'db> for ImportError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        let s = pretty.session();

        match self {
            ImportError::Projection { ty, error } => DebugTree::new()
                .with_prose("projection failed")
                .with_prose(format!("span: {}", ty.spec.span.inner().undurable(s)))
                .with_sublist(error.to_debug_tree(pretty)),
            ImportError::TraitFnOwner {
                instance: _,
                self_ty: _,
                method_idx: _,
                error,
            } => DebugTree::new()
                .with_prose("trait fn owner not WF")
                .with_sublist(error.to_debug_tree(pretty)),
            ImportError::InherentBlockEnv {
                self_ty: _,
                block: _,
                method_idx: _,
                error,
            } => DebugTree::new()
                .with_prose("inherent block env not WF")
                .with_sublist(error.to_debug_tree(pretty)),
            ImportError::NoReflexiveImpl { span, error } => DebugTree::new()
                .with_prose("no reflexive impl")
                .with_prose(format!("span: {}", span.undurable(s)))
                .with_sublist(error.to_debug_tree(pretty)),
            ImportError::BadRefPointee { ty, error } => DebugTree::new()
                .with_prose("bad ref pointee")
                .with_prose(format!("span: {}", ty.r(s).span.inner().undurable(s)))
                .with_sublist(error.to_debug_tree(pretty)),
            ImportError::BadGenerics {
                binder: _,
                env: _,
                args,
                error,
            } => DebugTree::new()
                .with_prose("bad generics")
                .with_prose(format!(
                    "span: {}",
                    {
                        if let [unique] = args.elems.r(s) {
                            unique.span(s)
                        } else if let [first, .., last] = args.elems.r(s) {
                            first.span(s).to(s, last.span(s))
                        } else {
                            Span::dummy(s)
                        }
                    }
                    .undurable(s)
                ))
                .with_sublist(error.to_debug_tree(pretty)),
            ImportError::BadTraitSpec { spec, error } => DebugTree::new()
                .with_prose("bad trait spec")
                .with_prose(format!("span: {}", spec.span.inner().undurable(s)))
                .with_sublist(error.to_debug_tree(pretty)),
            ImportError::HrtbNotCovered { binder, error } => DebugTree::new()
                .with_prose("HRTB not covered")
                .with_prose(format!("span: {}", binder.inner.span.inner().undurable(s)))
                .with_sublist(error.to_debug_tree(pretty)),
        }
    }
}

// === HRTB errors === //

#[derive(Debug, Clone)]
pub struct InstantiateHrtbUniversalError<'db> {
    pub value: HrtbBinder<'db>,
    pub normalize_errors: Vec<TraitSpecResolutionError<'db>>,
}

impl<'db> ToDebugTree<'db> for InstantiateHrtbUniversalError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("instantiate HRTB universal")
            .with_prose(format!("binder: {}", pretty.wrap(self.value)))
            .with_sublists(
                self.normalize_errors
                    .iter()
                    .map(|v| v.to_debug_tree(pretty)),
            )
    }
}

#[derive(Debug, Clone)]
pub struct InstantiateHrtbInferError<'db> {
    pub value: HrtbBinder<'db>,
    pub param_not_valid: Vec<HrtbInferParamNotValid<'db>>,
    pub normalize_errors: Vec<TraitSpecResolutionError<'db>>,
}

impl<'db> ToDebugTree<'db> for InstantiateHrtbInferError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("instantiate HRTB infer")
            .with_prose(format!("value: {}", pretty.wrap(self.value)))
            .with(|cx| {
                if self.param_not_valid.is_empty() {
                    return;
                }

                cx.push_prose("param not valid:");
                cx.push_sublist(self.param_not_valid.to_debug_tree(pretty));
            })
            .with(|cx| {
                if self.normalize_errors.is_empty() {
                    return;
                }

                cx.push_prose("normalize errors:");
                cx.push_sublist(self.normalize_errors.to_debug_tree(pretty));
            })
    }
}

#[derive(Debug, Clone)]
pub struct HrtbInferParamNotValid<'db> {
    pub idx: u32,
    pub kind: HrtbInferParamNotValidKind<'db>,
}

impl<'db> ToDebugTree<'db> for HrtbInferParamNotValid<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose(format!("idx: {}", self.idx))
            .with_sublist(self.kind.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum HrtbInferParamNotValidKind<'db> {
    RegionNotMet(Vec<GeneralOutlivesError<'db>>),
    TyNotMet(Vec<TraitClauseError<'db>>),
}

impl<'db> ToDebugTree<'db> for HrtbInferParamNotValidKind<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            HrtbInferParamNotValidKind::RegionNotMet(errors) => DebugTree::new()
                .with_prose("region not met")
                .with_sublist(errors.to_debug_tree(pretty)),
            HrtbInferParamNotValidKind::TyNotMet(errors) => DebugTree::new()
                .with_prose("ty not met")
                .with_sublist(errors.to_debug_tree(pretty)),
        }
    }
}

// === Infer instantiation errors === //

#[derive(Debug, Clone)]
pub struct BinderParamWfBinderError<'db> {
    pub binder: Obj<'db, GenericBinder<'db>>,
    pub params: TyOrReList<'db>,
    pub errors: Vec<BinderParamWfParamError<'db>>,
}

impl<'db> ToDebugTree<'db> for BinderParamWfBinderError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("binder param WF error")
            .with_sublist(self.errors.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub struct BinderParamWfParamError<'db> {
    pub idx: u32,
    pub kind: BinderParamWfParamErrorKind<'db>,
}

impl<'db> ToDebugTree<'db> for BinderParamWfParamError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose(format!("idx: {}", self.idx))
            .with_sublist(self.kind.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum BinderParamWfParamErrorKind<'db> {
    ClauseCannotImport(Vec<ImportError<'db>>),
    OutlivesNotMet(GeneralOutlivesError<'db>),
    ImplNotMet(UninstantiatedTraitImplError<'db>),
}

impl<'db> ToDebugTree<'db> for BinderParamWfParamErrorKind<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            BinderParamWfParamErrorKind::ClauseCannotImport(errors) => DebugTree::new()
                .with_prose("cannot import")
                .with_sublist(errors.to_debug_tree(pretty)),
            BinderParamWfParamErrorKind::OutlivesNotMet(error) => error.to_debug_tree(pretty),
            BinderParamWfParamErrorKind::ImplNotMet(error) => error.to_debug_tree(pretty),
        }
    }
}

#[derive(Debug, Clone)]
pub struct TraitSpecResolutionError<'db> {
    pub self_ty: Ty<'db>,
    pub spec: TraitSpec<'db>,
    pub culprits: Vec<TraitSpecResolutionErrorCulprit<'db>>,
}

impl<'db> ToDebugTree<'db> for TraitSpecResolutionError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("trait spec resolution error")
            .with_prose(format!("self ty: {}", pretty.wrap(self.self_ty)))
            .with_prose(format!("spec: {}", pretty.wrap(self.spec)))
            .with_sublist(self.culprits.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum TraitSpecResolutionErrorCulprit<'db> {
    AssocParaNotMet {
        idx: u32,
        error: Vec<TraitClauseError<'db>>,
    },
    ImplRejected(InstantiatedTraitImplError<'db>),
}

impl<'db> ToDebugTree<'db> for TraitSpecResolutionErrorCulprit<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            TraitSpecResolutionErrorCulprit::AssocParaNotMet { idx, error } => DebugTree::new()
                .with_prose(format!("idx: {}", idx))
                .with_sublist(error.to_debug_tree(pretty)),
            TraitSpecResolutionErrorCulprit::ImplRejected(error) => error.to_debug_tree(pretty),
        }
    }
}

#[derive(Debug, Clone)]
pub struct InherentImplBlockSatisfyError<'db> {
    pub block_clauses: Option<Box<ImplBlockSatisfyError<'db>>>,
    pub self_ty_unify: Option<Box<TyAndTyUnifyError<'db>>>,
}

impl<'db> ToDebugTree<'db> for InherentImplBlockSatisfyError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("inherent impl block satisfy error")
            .with(|cx| {
                let Some(block_clauses) = &self.block_clauses else {
                    return;
                };

                cx.push_prose("block clauses:");
                cx.push_sublist(block_clauses.to_debug_tree(pretty));
            })
            .with(|cx| {
                let Some(self_ty_unify) = &self.self_ty_unify else {
                    return;
                };

                cx.push_prose("self ty unify:");
                cx.push_sublist(self_ty_unify.to_debug_tree(pretty));
            })
    }
}

#[derive(Debug, Clone)]
pub struct ImplBlockSatisfyError<'db> {
    pub block: Obj<'db, ImplItem<'db>>,
    pub culprits: Vec<ImplBlockSatisfyErrorCulprit<'db>>,
}

impl<'db> ToDebugTree<'db> for ImplBlockSatisfyError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        let s = pretty.session();

        DebugTree::new()
            .with_prose("impl block satisfy error")
            .with_prose(format!(
                "block: {}",
                self.block.r(s).target.r(s).span.inner().undurable(s),
            ))
            .with_sublist(self.culprits.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum ImplBlockSatisfyErrorCulprit<'db> {
    SelfTyImportError(Vec<ImportError<'db>>),
    TargetTraitImportError(Vec<ImportError<'db>>),
    GenericsUnsatisfied(BinderParamWfBinderError<'db>),
}

impl<'db> ToDebugTree<'db> for ImplBlockSatisfyErrorCulprit<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            ImplBlockSatisfyErrorCulprit::SelfTyImportError(errors) => DebugTree::new()
                .with_prose("self ty import")
                .with_sublist(errors.to_debug_tree(pretty)),
            ImplBlockSatisfyErrorCulprit::TargetTraitImportError(errors) => DebugTree::new()
                .with_prose("target trait import")
                .with_sublist(errors.to_debug_tree(pretty)),
            ImplBlockSatisfyErrorCulprit::GenericsUnsatisfied(error) => error.to_debug_tree(pretty),
        }
    }
}

#[derive(Debug, Clone)]
pub struct FnInstanceResolutionError<'db> {
    pub instance: FnInstance<'db>,
    pub kind: FnInstanceResolutionErrorKind<'db>,
}

impl<'db> ToDebugTree<'db> for FnInstanceResolutionError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("fn instance resolution error")
            .with_prose(format!("instance: {}", pretty.wrap(self.instance)))
            .with_sublist(self.kind.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum FnInstanceResolutionErrorKind<'db> {
    Item {
        early_args_err: Option<Box<BinderParamWfBinderError<'db>>>,
        sig_import_err: Option<Vec<ImportError<'db>>>,
    },
    Trait {
        resolve_instance_err: Option<Box<TraitSpecResolutionError<'db>>>,
        early_args_err: Option<Box<BinderParamWfBinderError<'db>>>,
        sig_import_err: Option<Vec<ImportError<'db>>>,
    },
    Inherent {
        resolve_block_err: Option<Box<InherentImplBlockSatisfyError<'db>>>,
        early_args_err: Option<Box<BinderParamWfBinderError<'db>>>,
        sig_import_err: Option<Vec<ImportError<'db>>>,
    },
    AdtCtor {
        early_args_err: Option<Box<BinderParamWfBinderError<'db>>>,
        sig_import_err: Option<Vec<ImportError<'db>>>,
    },
}

impl<'db> ToDebugTree<'db> for FnInstanceResolutionErrorKind<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            FnInstanceResolutionErrorKind::Item {
                early_args_err,
                sig_import_err,
            } => DebugTree::new()
                .with_prose("item fn unsatisfied")
                .with(|cx| {
                    let Some(early_args_err) = early_args_err else {
                        return;
                    };

                    cx.push_prose("early args error:");
                    cx.push_sublist(early_args_err.to_debug_tree(pretty));
                })
                .with(|cx| {
                    let Some(sig_import_err) = sig_import_err else {
                        return;
                    };

                    cx.push_prose("sig import error:");
                    cx.push_sublist(sig_import_err.to_debug_tree(pretty));
                }),
            FnInstanceResolutionErrorKind::Trait {
                resolve_instance_err,
                early_args_err,
                sig_import_err,
            } => DebugTree::new()
                .with_prose("trait fn unsatisfied")
                .with(|cx| {
                    let Some(resolve_instance_err) = resolve_instance_err else {
                        return;
                    };

                    cx.push_prose("resolve instance error:");
                    cx.push_sublist(resolve_instance_err.to_debug_tree(pretty));
                })
                .with(|cx| {
                    let Some(early_args_err) = early_args_err else {
                        return;
                    };

                    cx.push_prose("early args error:");
                    cx.push_sublist(early_args_err.to_debug_tree(pretty));
                })
                .with(|cx| {
                    let Some(sig_import_err) = sig_import_err else {
                        return;
                    };

                    cx.push_prose("sig import error:");
                    cx.push_sublist(sig_import_err.to_debug_tree(pretty));
                }),
            FnInstanceResolutionErrorKind::Inherent {
                resolve_block_err,
                early_args_err,
                sig_import_err,
            } => DebugTree::new()
                .with_prose("inherent fn unsatisfied")
                .with(|cx| {
                    let Some(resolve_block_err) = resolve_block_err else {
                        return;
                    };

                    cx.push_prose("resolve block error:");
                    cx.push_sublist(resolve_block_err.to_debug_tree(pretty));
                })
                .with(|cx| {
                    let Some(early_args_err) = early_args_err else {
                        return;
                    };

                    cx.push_prose("early args error:");
                    cx.push_sublist(early_args_err.to_debug_tree(pretty));
                })
                .with(|cx| {
                    let Some(sig_import_err) = sig_import_err else {
                        return;
                    };

                    cx.push_prose("sig import error:");
                    cx.push_sublist(sig_import_err.to_debug_tree(pretty));
                }),
            FnInstanceResolutionErrorKind::AdtCtor {
                early_args_err,
                sig_import_err,
            } => DebugTree::new()
                .with_prose("ADT ctor fn unsatisfied")
                .with(|cx| {
                    let Some(early_args_err) = early_args_err else {
                        return;
                    };

                    cx.push_prose("early args error:");
                    cx.push_sublist(early_args_err.to_debug_tree(pretty));
                })
                .with(|cx| {
                    let Some(sig_import_err) = sig_import_err else {
                        return;
                    };

                    cx.push_prose("sig import error:");
                    cx.push_sublist(sig_import_err.to_debug_tree(pretty));
                }),
        }
    }
}

#[derive(Debug, Clone)]
pub enum TypeRelativeFnDefToOwnerError<'db> {
    Trait {
        item: Obj<'db, TraitItem<'db>>,
        method_idx: u32,
        self_ty: Ty<'db>,
        error: Box<InstantiatedTraitImplError<'db>>,
    },
}

impl<'db> ToDebugTree<'db> for TypeRelativeFnDefToOwnerError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        let s = pretty.session();

        match self {
            TypeRelativeFnDefToOwnerError::Trait {
                item,
                method_idx,
                self_ty,
                error,
            } => DebugTree::new()
                .with_prose("type relative fn def to owner error (trait)")
                .with_prose(format!("trait: {}", pretty.wrap(item.r(s).item)))
                .with_prose(format!(
                    "method: {}",
                    item.r(s).methods[*method_idx as usize].r(s).name.text
                ))
                .with_prose(format!("self type: {}", pretty.wrap(self_ty)))
                .with_sublist(error.to_debug_tree(pretty)),
        }
    }
}

// === Unification Promises === //

#[derive(Debug, Clone)]
pub struct TyAndTyUnifyError<'db> {
    pub lhs: Ty<'db>,
    pub rhs: Ty<'db>,
    pub mode: RelationMode,
    pub kind: TyAndTyUnifyErrorKind<'db>,
}

impl<'db> ToDebugTree<'db> for TyAndTyUnifyError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("cannot unify")
            .with_prose(format!("LHS: {}", pretty.wrap(self.lhs)))
            .with_prose(format!("RHS: {}", pretty.wrap(self.rhs)))
            .with_prose(format!("mode: {:?}", self.mode))
            .with_sublist(self.kind.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum TyAndTyUnifyErrorKind<'db> {
    Structural(Vec<TyAndTyUnifyCulprit<'db>>),
    Region(Vec<ReAndReUnifyError>),
}

impl<'db> ToDebugTree<'db> for TyAndTyUnifyErrorKind<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            TyAndTyUnifyErrorKind::Structural(culprits) => DebugTree::new()
                .with_prose("structural error")
                .with_sublist(culprits.to_debug_tree(pretty)),
            TyAndTyUnifyErrorKind::Region(culprits) => DebugTree::new()
                .with_prose("region error")
                .with_sublist(culprits.to_debug_tree(pretty)),
        }
    }
}

#[derive(Debug, Clone)]
pub struct TyAndTyRegionUnifyError<'db> {
    pub lhs: Ty<'db>,
    pub rhs: Ty<'db>,
    pub mode: RelationMode,
    pub regions: Vec<ReAndReUnifyError>,
}

impl<'db> ToDebugTree<'db> for TyAndTyRegionUnifyError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("ty and ty region error")
            .with_prose(format!("LHS: {}", pretty.wrap(self.lhs)))
            .with_prose(format!("RHS: {}", pretty.wrap(self.rhs)))
            .with_prose(format!("mode: {:?}", self.mode))
            .with_sublist(self.regions.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub struct ReAndReUnifyError {
    pub lhs: SmallVec<[Re; 1]>,
    pub rhs: SmallVec<[Re; 1]>,
    pub mode: RelationMode,
    pub causes: Vec<ReAndReUnifyErrorCause>,
}

impl<'db> ToDebugTree<'db> for ReAndReUnifyError {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("re and re unify error")
            .with_prose(format!(
                "LHS: {}",
                format_list(
                    self.lhs.iter().map(|v| pretty.wrap(v)),
                    SimpleListFormatGlue::PLUS_LIST
                )
            ))
            .with_prose(format!(
                "RHS: {}",
                format_list(
                    self.rhs.iter().map(|v| pretty.wrap(v)),
                    SimpleListFormatGlue::PLUS_LIST
                )
            ))
            .with_prose(format!("mode: {:?}", self.mode))
            .with_sublist(self.causes.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub struct ReAndReUnifyErrorCause {
    pub requires_var: UniversalReVar,
    pub to_outlive: Vec<Re>,
}

impl<'db> ToDebugTree<'db> for ReAndReUnifyErrorCause {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose(format!("requires var: {}", pretty.wrap(self.requires_var),))
            .with_prose(format!(
                "to outlive: {}",
                format_list(
                    self.to_outlive.iter().map(|v| pretty.wrap(v)),
                    SimpleListFormatGlue::PLUS_LIST
                )
            ))
    }
}

// === Unification structural errors === //

#[derive(Debug, Clone)]
pub struct TyAndTyStructuralUnifyError<'db> {
    pub origin_lhs: Ty<'db>,
    pub origin_rhs: Ty<'db>,
    pub culprits: Vec<TyAndTyUnifyCulprit<'db>>,
}

impl<'db> ToDebugTree<'db> for TyAndTyStructuralUnifyError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("ty and ty structural error")
            .with_prose(format!("LHS: {}", pretty.wrap(self.origin_lhs)))
            .with_prose(format!("RHS: {}", pretty.wrap(self.origin_rhs)))
            .with_sublist(self.culprits.to_debug_tree(pretty))
    }
}

#[derive(Debug, Clone)]
pub enum TyAndTyUnifyCulprit<'db> {
    Types(Ty<'db>, Ty<'db>),
    ClauseLists(TraitClauseList<'db>, TraitClauseList<'db>),
    Params(TraitParam<'db>, TraitParam<'db>),
    Occurs(InferTyOccursError<'db>),
    LeaksUniversal(InferTyLeaksUniversalError<'db>),
    LeaksHrtbVar(InferTyLeaksHrtbVarError),
    NotPermittedSolid(SimpleTySet, Ty<'db>),
    NotPermittedFloating(SimpleTySet, SimpleTySet),
}

impl<'db> ToDebugTree<'db> for TyAndTyUnifyCulprit<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            TyAndTyUnifyCulprit::Types(lhs, rhs) => DebugTree::new()
                .with_prose("type mismatch")
                .with_prose(format!("LHS: {}", pretty.wrap(lhs)))
                .with_prose(format!("RHS: {}", pretty.wrap(rhs))),
            TyAndTyUnifyCulprit::ClauseLists(lhs, rhs) => DebugTree::new()
                .with_prose("clause mismatch")
                .with_prose(format!("LHS: {}", pretty.wrap(lhs)))
                .with_prose(format!("RHS: {}", pretty.wrap(rhs))),
            TyAndTyUnifyCulprit::Params(lhs, rhs) => DebugTree::new()
                .with_prose("param mismatch")
                .with_prose(format!(
                    "LHS: {}",
                    match lhs {
                        TraitParam::Equals(v) => format!("equals {}", pretty.wrap(v)),
                        TraitParam::Unspecified(v) => format!("unspec {}", pretty.wrap(v)),
                    }
                ))
                .with_prose(format!(
                    "RHS: {}",
                    match rhs {
                        TraitParam::Equals(v) => format!("equals {}", pretty.wrap(v)),
                        TraitParam::Unspecified(v) => format!("unspec {}", pretty.wrap(v)),
                    }
                )),
            TyAndTyUnifyCulprit::Occurs(error) => error.to_debug_tree(pretty),
            TyAndTyUnifyCulprit::LeaksUniversal(error) => error.to_debug_tree(pretty),
            TyAndTyUnifyCulprit::LeaksHrtbVar(error) => error.to_debug_tree(pretty),
            TyAndTyUnifyCulprit::NotPermittedSolid(lhs, rhs) => DebugTree::new()
                .with_prose("bad infer restriction solid")
                .with_prose(format!("LHS: {}", pretty.wrap(lhs)))
                .with_prose(format!("RHS: {}", pretty.wrap(rhs))),
            TyAndTyUnifyCulprit::NotPermittedFloating(lhs, rhs) => DebugTree::new()
                .with_prose("bad infer restriction floating")
                .with_prose(format!("LHS: {}", pretty.wrap(lhs)))
                .with_prose(format!("RHS: {}", pretty.wrap(rhs))),
        }
    }
}

#[derive(Debug, Clone)]
pub struct InferTyOccursError<'db> {
    pub var: InferTyVar,
    pub occurs_in: Ty<'db>,
}

impl<'db> ToDebugTree<'db> for InferTyOccursError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("infer ty reoccurs")
            .with_prose(format!("var: {}", pretty.wrap(self.var)))
            .with_prose(format!("occurs in: {}", pretty.wrap(self.occurs_in)))
    }
}

#[derive(Debug, Clone)]
pub struct InferTyLeaksUniversalError<'db> {
    pub var: InferTyVar,
    pub max_universe: HrtbUniverse,
    pub leaks_universal: UniversalTy<'db>,
}

impl<'db> ToDebugTree<'db> for InferTyLeaksUniversalError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("infer ty leaks universe")
            .with_prose(format!("var: {}", pretty.wrap(self.var)))
            .with_prose(format!("max universe: {}", self.max_universe.level()))
            .with_prose(format!(
                "leaks universal: {}",
                pretty.wrap(self.leaks_universal)
            ))
            .with_prose(format!(
                "which has universe: {}",
                pretty
                    .ccx()
                    .lookup_universal_ty_hrtb_universe(self.leaks_universal)
                    .level(),
            ))
    }
}

#[derive(Debug, Clone)]
pub struct InferTyLeaksHrtbVarError {
    pub var: InferTyVar,
}

impl<'db> ToDebugTree<'db> for InferTyLeaksHrtbVarError {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("infer ty leaks HRTB var")
            .with_prose(format!("var: {}", pretty.wrap(self.var)))
    }
}

#[derive(Debug, Clone)]
pub struct TyAndSimpleTySetUnifyError<'db> {
    pub lhs: Ty<'db>,
    pub rhs: SimpleTySet,
}

impl<'db> ToDebugTree<'db> for TyAndSimpleTySetUnifyError<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        DebugTree::new()
            .with_prose("ty and simple ty unify")
            .with_prose(format!("LHS: {}", pretty.wrap(self.lhs)))
            .with_prose(format!("RHS: {}", pretty.wrap(self.rhs)))
    }
}

// === Obligation errors === //

pub type ObligationResult<'db, T = ObligationTermination> = Result<T, ObligationNotReady<'db>>;

#[derive(Debug)]
pub enum ObligationTermination {
    Finished,
    CommitAndKeep { made_progress: bool },
    FuelExhausted(ClauseFuelKillId),
}

#[derive(Debug, Clone)]
pub enum ObligationNotReady<'db> {
    UnresolvedInfer(InferTyVar),
    ElabStillResolving,
    MultipleApplicableImpls,
    CoverMissingInfer {
        missing_mentions: Vec<UniversalTy<'db>>,
    },
    RequestMissingElaboration(UniversalTy<'db>),
}

impl<'db> ToDebugTree<'db> for ObligationNotReady<'db> {
    fn to_debug_tree(&self, pretty: &ClausePrettyFmtCx<'db, '_>) -> DebugTree {
        match self {
            ObligationNotReady::UnresolvedInfer(var) => DebugTree::new()
                .with_prose("cannot progress")
                .with_prose(format!("{} could not be inferred", pretty.wrap(var))),
            ObligationNotReady::ElabStillResolving => DebugTree::new()
                .with_prose("cannot progress")
                .with_prose("elab still resolving"),
            ObligationNotReady::MultipleApplicableImpls => DebugTree::new()
                .with_prose("cannot progress")
                .with_prose("multiple applicable impls"),
            ObligationNotReady::CoverMissingInfer { missing_mentions } => DebugTree::new()
                .with_prose("cannot progress")
                .with_prose("missing infer var while checking cover")
                .with_prose("missing mentions:")
                .with_sublists(
                    missing_mentions
                        .iter()
                        .map(|v| DebugTree::new().with_prose(format!("{}", pretty.wrap(v)))),
                ),
            ObligationNotReady::RequestMissingElaboration(_) => unreachable!(),
        }
    }
}
