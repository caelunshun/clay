use crate::{
    flags,
    semantic::{
        analysis::TyCtxt,
        infer::{
            AnyPromiseHandle, FloatingInferVar, GeneralOutlivesError, GeneralOutlivesErrorKind,
            HrtbUniverse, ImplCache, InstantiatedTraitImplError, InstantiatedTraitImplErrorKind,
            MultiPromise, MultiPromiseBuilder, NotCoveredError, ObligationNotReady,
            ObligationTermination, Promise, PromiseHandle, PromiseMode, PromiseResolutionQueue,
            ReAndReUnifyError, ReConstraintOrder, RePermissionFlags, TyAndSimpleTySetUnifyError,
            TyAndTyRegionUnifyError, TyAndTyStructuralUnifyError, TyAndTyUnifyError,
            TyAndTyUnifyErrorKind, UnifyCx, UnifyCxMode, UniversalElaboration,
        },
        syntax::{
            InferTyVar, InferTyVarSourceInfo, LangItems, Re, RelationMode, SimpleTySet,
            TraitClause, TraitClauseList, TraitParam, TraitSpec, Ty, TyKind, TyOrRe, TyOrReList,
            UniversalReVar, UniversalReVarSourceInfo, UniversalTy, UniversalTyProj,
            UniversalTyProjIdx, UniversalTyProjInner, UniversalTyRoot, UniversalTyRootSourceInfo,
        },
    },
    utils::salsa::ListIntern,
};
use balsa::Session;
use clay_core::FastHashMap;
use index_vec::IndexVec;
use salsa::SalsaValue;
use std::{
    mem,
    num::NonZeroU32,
    rc::Rc,
    sync::atomic::{AtomicU32, Ordering::*},
};

// === Obligation Definitions === //

#[derive(Debug, Clone, SalsaValue)]
pub enum ClauseObligation<'db> {
    TyMeetsTrait {
        handle: PromiseHandle<'db, InstantiatedTraitImplError<'db>>,
        fuel: ClauseFuel,
        universe: HrtbUniverse,
        lhs: Ty<'db>,
        rhs: TraitSpec<'db>,
    },
    Outlives {
        handle: Option<PromiseHandle<'db, GeneralOutlivesError<'db>>>,
        order: ReConstraintOrder,
        mode: RelationMode,
        flags_if_applicable: RePermissionFlags,
        lhs: TyOrReList<'db>,
        rhs: TyOrReList<'db>,
    },
    Covered {
        handle: PromiseHandle<'db, NotCoveredError<'db>>,
        must_mention: Rc<FastHashMap<UniversalTy<'db>, u32>>,
        in_type: Option<Ty<'db>>,
        in_trait: Option<TraitSpec<'db>>,
    },
    PollElaboration {
        universal: UniversalTy<'db>,
    },
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct ClauseFuelKillId(u32);

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct ClauseFuel {
    remaining: u32,
    kill_id: ClauseFuelKillId,
}

impl ClauseFuel {
    pub fn new() -> Self {
        static GEN: AtomicU32 = AtomicU32::new(0);

        Self {
            remaining: 128,
            kill_id: ClauseFuelKillId(GEN.fetch_add(1, Relaxed)),
        }
    }

    pub fn consume(self) -> Self {
        Self {
            remaining: self.remaining.saturating_sub(1),
            kill_id: self.kill_id,
        }
    }

    pub fn is_exhausted(self) -> bool {
        self.remaining == 0
    }

    pub fn remaining(self) -> u32 {
        self.remaining
    }

    pub fn kill_id(self) -> ClauseFuelKillId {
        self.kill_id
    }
}

// === ClauseCx Definition === //

/// A type inference context for solving type obligations of the form...
///
/// - `Region: Region`
/// - `Type = Type`
/// - `Type: Clauses`
/// - `well-formed Type`
///
/// Obligations are enqueued out of order and the context solves them as inference variables arrive.
///
/// This context is built on top of an [`UnifyCx`].
///
/// ## Multi-Pass Checking
///
/// This context has two modes: region unaware and region aware.
///
/// - The region unaware mode just solves for type equalities, making it ideal for a first pass of
///   type-checker where one just wants to solve for type inference variables. This process is
///   allowed to fail.
///
/// - The region aware mode can take the solved inference types and, after replacing all the erased
///   regions within those solved inference types with fresh region inference variables, it can run
///   a second pass of type-checking to ensure that region inference is correct.
///
/// If all the types checked with a region aware check were obtained by a prior region unaware
/// type-check, the inference methods will never return type errors—only region errors.
///
/// This two-pass design is necessary because we want each inferred expression type to have its own
/// set of fresh region inference variables. If we instead tried to do type solving in a single
/// pass, we'd either have to...
///
/// a) Wait until a source expression's type is fully solved so that we can replace all its regions
///    with fresh region variables, which could prevent us from properly inferring certain patterns.
///
/// b) Equate source expression types without instantiating fresh new inference variable for each of
///    them, preventing us from handling region-based sub-typing. This is what using a region-aware
///    mode for the first inference pass would accomplish.
///
/// Note that, if there are no type inference variables involved in your seed queries (e.g. when
/// WF-checking traits), you can immediately skip to region aware checking.
#[derive(Clone)]
pub struct ClauseCx<'db, 'a> {
    tcx: &'a TyCtxt<'db, 'a>,
    ucx: UnifyCx<'db>,
    pending_obligations: Vec<ClauseObligationState<'db>>,
    promise_resolutions: PromiseResolutionQueue<'db>,
    promise_mode: PromiseMode,
    universal_roots: IndexVec<UniversalTyRoot, UniversalTyRootDescriptor<'db>>,
    universal_projs: IndexVec<UniversalTyProjIdx, UniversalTyProjDescriptor<'db>>,
    re_constraint_gen: ReConstraintOrder,
}

#[derive(Clone, SalsaValue)]
struct ClauseObligationState<'db> {
    kind: ClauseObligation<'db>,
    not_ready: Option<ObligationNotReady<'db>>,
}

#[derive(Clone, SalsaValue)]
struct UniversalTyRootDescriptor<'db> {
    direct_clauses: Option<TraitClauseList<'db>>,
    elaboration: Option<UniversalElaboration<'db>>,
}

#[derive(Clone, SalsaValue)]
struct UniversalTyProjDescriptor<'db> {
    direct_clauses: Option<TraitClauseList<'db>>,
    elaboration: Option<UniversalElaboration<'db>>,
}

impl<'db, 'a> ClauseCx<'db, 'a> {
    pub fn new(tcx: &'a TyCtxt<'db, 'a>, mode: UnifyCxMode) -> Self {
        Self {
            tcx,
            ucx: UnifyCx::new(tcx.session(), mode),
            pending_obligations: Vec::new(),
            promise_resolutions: PromiseResolutionQueue::default(),
            promise_mode: PromiseMode::RootContext,
            universal_roots: IndexVec::new(),
            universal_projs: IndexVec::new(),
            re_constraint_gen: ReConstraintOrder(const { NonZeroU32::new(1).unwrap() }),
        }
    }

    pub fn tcx(&self) -> &'a TyCtxt<'db, 'a> {
        self.tcx
    }

    pub fn session(&self) -> &'db Session {
        self.ucx.session()
    }

    pub fn impl_cache(&self) -> &'a ImplCache<'db> {
        self.tcx.impl_cache
    }

    pub fn lang_items(&self) -> &'a LangItems<'db> {
        self.tcx.lang_items
    }

    pub fn ucx(&self) -> &UnifyCx<'db> {
        &self.ucx
    }

    pub fn ucx_mut(&mut self) -> &mut UnifyCx<'db> {
        &mut self.ucx
    }

    pub fn promise_mode(&self) -> PromiseMode {
        self.promise_mode
    }

    pub fn make_probe_mode(&mut self) {
        self.promise_mode = PromiseMode::ProbeContext;
    }

    pub fn with_probe_mode(mut self) -> Self {
        self.make_probe_mode();
        self
    }

    pub fn mode(&self) -> UnifyCxMode {
        self.ucx().mode()
    }

    pub fn next_re_constraint(&mut self) -> ReConstraintOrder {
        let curr = self.re_constraint_gen;
        self.re_constraint_gen.0 = self.re_constraint_gen.0.checked_add(1).unwrap();
        curr
    }
}

// === Obligation Runner === //

impl<'db> ClauseCx<'db, '_> {
    pub(super) fn push_obligation(&mut self, kind: ClauseObligation<'db>) {
        self.pending_obligations.push(ClauseObligationState {
            kind,
            not_ready: None,
        });
    }

    pub fn poll_obligations(&mut self) {
        loop {
            let mut made_progress = false;

            // Process all obligations back to front.
            let mut curr_idx = self.pending_obligations.len();

            while curr_idx > 0 {
                curr_idx -= 1;

                let kind = self.pending_obligations[curr_idx].kind.clone();

                let mut fork = self.clone();

                let res = match kind {
                    ClauseObligation::TyMeetsTrait {
                        handle,
                        fuel,
                        universe,
                        lhs,
                        rhs,
                    } => fork
                        .run_oblige_ty_meets_trait_instantiated(handle, fuel, universe, lhs, rhs),
                    ClauseObligation::Outlives {
                        handle,
                        order,
                        mode,
                        flags_if_applicable,
                        lhs,
                        rhs,
                    } => fork.run_oblige_ty_outlives_re(
                        handle,
                        order,
                        mode,
                        flags_if_applicable,
                        lhs,
                        rhs,
                    ),
                    ClauseObligation::Covered {
                        handle,
                        must_mention,
                        in_type,
                        in_trait,
                    } => fork.run_oblige_covered(handle, must_mention, in_type, in_trait),
                    ClauseObligation::PollElaboration { universal } => {
                        fork.run_poll_elaboration(universal)
                    }
                };

                // If we finished processing the obligation, remove it from the queue and mark
                // progress so we can continue processing.
                match res {
                    Ok(kind) => {
                        *self = fork;

                        match kind {
                            ObligationTermination::Finished => {
                                made_progress = true;
                                self.pending_obligations.swap_remove(curr_idx);

                                break;
                            }
                            ObligationTermination::CommitAndKeep {
                                made_progress: self_made_progress,
                            } => {
                                if self_made_progress {
                                    made_progress = true;
                                    break;
                                } else {
                                    continue;
                                }
                            }
                            ObligationTermination::FuelExhausted(kill_id) => {
                                made_progress = true;
                                self.pending_obligations.swap_remove(curr_idx);

                                self.kill_obligations_with_id(kill_id);
                                break;
                            }
                        }
                    }
                    Err(err) => {
                        match err {
                            ObligationNotReady::RequestMissingElaboration(universal) => {
                                self.elaborate_universal_immediately(universal);
                                made_progress = true;
                            }
                            _ => {
                                // (fallthrough)
                            }
                        }

                        self.pending_obligations[curr_idx].not_ready = Some(err);
                    }
                }
            }

            mem::take(&mut self.promise_resolutions).flush(self);

            if !made_progress {
                break;
            }
        }
    }

    fn kill_obligations_with_id(&mut self, kill_id: ClauseFuelKillId) {
        let mut to_accept = Vec::<Box<dyn AnyPromiseHandle<'db>>>::new();

        self.pending_obligations.retain(|obligation| {
            let other_kill_id = match obligation.kind {
                ClauseObligation::Outlives { .. }
                | ClauseObligation::PollElaboration { .. }
                | ClauseObligation::Covered { .. } => None,
                ClauseObligation::TyMeetsTrait { fuel, .. } => Some(fuel.kill_id()),
            };

            let should_kill = Some(kill_id) == other_kill_id;

            if should_kill {
                match &obligation.kind {
                    ClauseObligation::Outlives { .. }
                    | ClauseObligation::PollElaboration { .. }
                    | ClauseObligation::Covered { .. } => unreachable!(),
                    ClauseObligation::TyMeetsTrait { handle, .. } => {
                        to_accept.push(Box::new(handle.clone()));
                    }
                }
            }

            !should_kill
        });

        for to_accept in to_accept {
            to_accept.accept(self);
        }
    }

    pub fn verify(&mut self) {
        self.poll_obligations();

        while let Some(state) = self.pending_obligations.pop() {
            match &state.kind {
                ClauseObligation::TyMeetsTrait {
                    handle,
                    fuel: _,
                    universe: _,
                    lhs,
                    rhs,
                } => {
                    let not_ready = state.not_ready.clone().unwrap();

                    handle.reject_now(
                        self,
                        InstantiatedTraitImplError {
                            lhs: *lhs,
                            lhs_elab: None,
                            rhs: *rhs,
                            kind: InstantiatedTraitImplErrorKind::CannotProgress(not_ready),
                        },
                    );
                }
                ClauseObligation::Outlives {
                    handle,
                    order: _,
                    mode,
                    flags_if_applicable: _,
                    lhs,
                    rhs,
                } => {
                    let not_ready = state.not_ready.clone().unwrap();

                    if let Some(handle) = handle {
                        handle.reject_now(
                            self,
                            GeneralOutlivesError {
                                mode: *mode,
                                lhs: *lhs,
                                rhs: *rhs,
                                error: GeneralOutlivesErrorKind::NotReady(not_ready),
                            },
                        );
                    }
                }
                ClauseObligation::PollElaboration { universal: _ } => {
                    // (ignored)
                }
                ClauseObligation::Covered {
                    handle,
                    must_mention: _,
                    in_type,
                    in_trait,
                } => {
                    let not_ready = state.not_ready.clone().unwrap();

                    let ObligationNotReady::CoverMissingInfer { missing_mentions } = not_ready
                    else {
                        unreachable!()
                    };

                    handle.reject_now(
                        self,
                        NotCoveredError {
                            missing_mentions,
                            in_trait: *in_trait,
                            in_type: *in_type,
                        },
                    );
                }
            }
        }

        let errors = self.ucx.verify();

        if flags::should_print_ccx_region_graph() {
            println!("=== VERIFICATION ===");
            println!("{}", self.ucx.region_graphviz(self));
            println!("Errors...");
        }

        errors.flush(self);

        if flags::should_print_ccx_region_graph() {
            println!("==============");
        }
    }
}

// === Basic operations === //

impl<'db> ClauseCx<'db, '_> {
    pub fn fresh_ty_infer_var_restricted(
        &mut self,
        max_universe: HrtbUniverse,
        source_info: InferTyVarSourceInfo<'db>,
        perm_set: SimpleTySet,
    ) -> InferTyVar {
        self.ucx_mut()
            .fresh_ty_infer_var(max_universe, source_info, perm_set)
    }

    pub fn fresh_ty_infer_restricted(
        &mut self,
        max_universe: HrtbUniverse,
        source_info: InferTyVarSourceInfo<'db>,
        perm_set: SimpleTySet,
    ) -> Ty<'db> {
        let s = self.session();

        TyKind::InferVar(self.fresh_ty_infer_var_restricted(max_universe, source_info, perm_set))
            .intern(s)
    }

    pub fn fresh_ty_infer_var(
        &mut self,
        max_universe: HrtbUniverse,
        source_info: InferTyVarSourceInfo<'db>,
    ) -> InferTyVar {
        self.fresh_ty_infer_var_restricted(max_universe, source_info, SimpleTySet::all())
    }

    pub fn fresh_ty_infer(
        &mut self,
        max_universe: HrtbUniverse,
        source_info: InferTyVarSourceInfo<'db>,
    ) -> Ty<'db> {
        self.fresh_ty_infer_restricted(max_universe, source_info, SimpleTySet::all())
    }

    pub fn next_ty_infer_var(&self) -> InferTyVar {
        self.ucx().next_ty_infer_var()
    }

    pub fn lookup_ty_infer_var_without_poll(
        &self,
        var: InferTyVar,
    ) -> Result<Ty<'db>, FloatingInferVar<'_>> {
        self.ucx().lookup_ty_infer_var(var)
    }

    pub fn lookup_ty_infer_var_after_poll(
        &mut self,
        var: InferTyVar,
    ) -> Result<Ty<'db>, FloatingInferVar<'_>> {
        self.poll_obligations();
        self.lookup_ty_infer_var_without_poll(var)
    }

    pub fn peel_ty_infer_var_without_poll(&self, ty: Ty<'db>) -> Ty<'db> {
        self.ucx().peel_ty_infer_var(ty)
    }

    pub fn peel_ty_infer_var_after_poll(&mut self, ty: Ty<'db>) -> Ty<'db> {
        self.poll_obligations();
        self.peel_ty_infer_var_without_poll(ty)
    }

    pub fn fresh_re_infer(&mut self) -> Re {
        self.ucx_mut().fresh_re_infer()
    }

    pub fn fresh_re_universal(&mut self, src_info: UniversalReVarSourceInfo<'db>) -> Re {
        self.ucx_mut().fresh_re_universal(src_info)
    }

    pub fn lookup_universal_re_src_info(
        &self,
        var: UniversalReVar,
    ) -> UniversalReVarSourceInfo<'db> {
        self.ucx().lookup_universal_re_src_info(var)
    }

    pub fn permit_re_and_re(
        &mut self,
        mode: RelationMode,
        flags: RePermissionFlags,
        lhs: impl IntoIterator<Item = Re>,
        rhs: impl IntoIterator<Item = Re>,
    ) {
        self.ucx_mut().permit_re_and_re(mode, flags, lhs, rhs);
    }

    pub fn init_re_universal_var_direct_clauses(&mut self, var: Re, clauses: TraitClauseList<'db>) {
        let s = self.session();

        for clause in clauses.r(s) {
            let TraitClause::Outlives(permitted_outlive_dir, permitted_outlive) = *clause else {
                unreachable!();
            };

            self.permit_outlives(
                permitted_outlive_dir.to_mode(),
                RePermissionFlags::IDEALIZE_RHS,
                var,
                permitted_outlive,
            );
        }
    }

    pub fn lookup_infer_ty_src_info(&self, var: InferTyVar) -> InferTyVarSourceInfo<'db> {
        self.ucx().lookup_infer_ty_src_info(var)
    }

    pub fn oblige_ty_unifies_ty(
        &mut self,
        mode: RelationMode,
        lhs: Ty<'db>,
        rhs: Ty<'db>,
    ) -> Promise<'db, TyAndTyUnifyError<'db>> {
        match self.unify_ty_and_ty(mode, lhs, rhs) {
            Ok(promise) => promise.map(move |_ccx, error| TyAndTyUnifyError {
                lhs,
                rhs,
                mode,
                kind: TyAndTyUnifyErrorKind::Region(error.regions),
            }),
            Err(err) => {
                let (promise, handle) = Promise::new();

                self.promise_resolutions.queue_reject(
                    handle,
                    TyAndTyUnifyError {
                        lhs,
                        rhs,
                        mode,
                        kind: TyAndTyUnifyErrorKind::Structural(err.culprits),
                    },
                );

                promise
            }
        }
    }

    pub fn unify_ty_and_ty(
        &mut self,
        mode: RelationMode,
        lhs: Ty<'db>,
        rhs: Ty<'db>,
    ) -> Result<Promise<'db, TyAndTyRegionUnifyError<'db>>, Box<TyAndTyStructuralUnifyError<'db>>>
    {
        let order = self.next_re_constraint();
        self.ucx_mut().unify_ty_and_ty(order, mode, lhs, rhs)
    }

    pub fn unify_ty_and_simple_set(
        &mut self,
        lhs: Ty<'db>,
        rhs: SimpleTySet,
    ) -> Result<(), TyAndSimpleTySetUnifyError<'db>> {
        self.ucx_mut().unify_ty_and_simple_set(lhs, rhs)
    }

    pub fn unify_re_and_re(
        &mut self,
        mode: RelationMode,
        lhs: impl IntoIterator<Item = Re>,
        rhs: impl IntoIterator<Item = Re>,
    ) -> Promise<'db, ReAndReUnifyError> {
        let order = self.next_re_constraint();

        self.ucx_mut().unify_re_and_re(order, mode, lhs, rhs)
    }

    pub fn oblige_re_meets_clauses(
        &mut self,
        lhs: Re,
        rhs: TraitClauseList<'db>,
    ) -> MultiPromise<'db, GeneralOutlivesError<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        for &clause in rhs.r(s) {
            match clause {
                TraitClause::Outlives(dir, rhs) => {
                    self.oblige_outlives(dir.to_mode(), lhs, rhs)
                        .join(&mut collector);
                }
                TraitClause::Trait(_) => {
                    unreachable!()
                }
            }
        }

        collector.finish()
    }
}

// === Universal Management === //

impl<'db> ClauseCx<'db, '_> {
    pub fn fresh_ty_universal_root_idx(
        &mut self,
        in_universe: HrtbUniverse,
        src_info: UniversalTyRootSourceInfo<'db>,
    ) -> UniversalTyRoot {
        let var = self
            .ucx_mut()
            .fresh_ty_universal_root(in_universe, src_info);

        let var_shadow = self.universal_roots.push(UniversalTyRootDescriptor {
            direct_clauses: None,
            elaboration: None,
        });
        debug_assert_eq!(var, var_shadow);

        var
    }

    pub fn fresh_ty_universal_root(
        &mut self,
        in_universe: HrtbUniverse,
        src_info: UniversalTyRootSourceInfo<'db>,
    ) -> Ty<'db> {
        let s = self.session();

        TyKind::Universal(UniversalTy::Root(
            self.fresh_ty_universal_root_idx(in_universe, src_info),
        ))
        .intern(s)
    }

    pub fn fresh_ty_universal_proj_unwrapped(
        &mut self,
        target: UniversalTy<'db>,
        as_spec: TraitSpec<'db>,
        assoc_idx: u32,
    ) -> UniversalTyProj<'db> {
        let s = self.session();

        let cache_idx = self.universal_projs.push(UniversalTyProjDescriptor {
            direct_clauses: None,
            elaboration: None,
        });

        let as_spec = TraitSpec {
            def: as_spec.def,
            params: as_spec
                .params
                .r(s)
                .iter()
                .enumerate()
                .map(|(idx, &para)| {
                    if idx >= *as_spec.def.r(s).regular_generic_count as usize {
                        TraitParam::Unspecified(ListIntern::new_empty(s))
                    } else {
                        debug_assert!(matches!(para, TraitParam::Equals(_)));
                        para
                    }
                })
                .intern(s),
        };

        UniversalTyProjInner {
            target,
            as_spec,
            assoc_idx,
            cache_idx,
        }
        .intern(s)
    }

    pub fn fresh_ty_universal_proj(
        &mut self,
        target: UniversalTy<'db>,
        as_spec: TraitSpec<'db>,
        assoc_idx: u32,
    ) -> UniversalTy<'db> {
        UniversalTy::Projection(self.fresh_ty_universal_proj_unwrapped(target, as_spec, assoc_idx))
    }

    pub fn init_any_universal_direct_clauses(
        &mut self,
        var: TyOrRe<'db>,
        clauses: TraitClauseList<'db>,
    ) {
        let s = self.session();

        match var {
            TyOrRe::Re(var) => self.init_re_universal_var_direct_clauses(var, clauses),
            TyOrRe::Ty(var) => {
                let TyKind::Universal(universal) = *var.r(s) else {
                    unreachable!()
                };

                self.init_ty_universal_direct_clauses(universal, clauses);
            }
        }
    }

    pub fn init_ty_universal_direct_clauses(
        &mut self,
        universal: UniversalTy<'db>,
        clauses: TraitClauseList<'db>,
    ) {
        let s = self.session();

        match universal {
            UniversalTy::Root(idx) => {
                let descriptor = &mut self.universal_roots[idx];

                assert!(descriptor.direct_clauses.is_none());
                descriptor.direct_clauses = Some(clauses);
            }
            UniversalTy::Projection(inner) => {
                let descriptor = &mut self.universal_projs[inner.r(s).cache_idx];

                assert!(descriptor.direct_clauses.is_none());
                descriptor.direct_clauses = Some(clauses);
            }
        }
    }

    pub fn direct_ty_universal_clauses_possibly_floating(
        &self,
        universal: UniversalTy<'db>,
    ) -> TraitClauseList<'db> {
        let s = self.session();

        match universal {
            UniversalTy::Root(idx) => self.universal_roots[idx].direct_clauses.unwrap(),
            UniversalTy::Projection(inner) => self.universal_projs[inner.r(s).cache_idx]
                .direct_clauses
                .unwrap(),
        }
    }

    pub fn lookup_universal_ty_root_src_info(
        &self,
        idx: UniversalTyRoot,
    ) -> UniversalTyRootSourceInfo<'db> {
        self.ucx().lookup_universal_ty_root_src_info(idx)
    }

    pub fn lookup_universal_ty_hrtb_universe(&self, universal: UniversalTy<'db>) -> &HrtbUniverse {
        self.ucx().lookup_universal_ty_hrtb_universe(universal)
    }

    pub(super) fn universal_ty_elaboration_state(
        &self,
        universal: UniversalTy<'db>,
    ) -> Option<&UniversalElaboration<'db>> {
        let s = self.session();

        match universal {
            UniversalTy::Root(idx) => self.universal_roots[idx].elaboration.as_ref(),
            UniversalTy::Projection(proj) => self.universal_projs[proj.r(s).cache_idx]
                .elaboration
                .as_ref(),
        }
    }

    pub(super) fn universal_ty_elaboration_state_mut(
        &mut self,
        universal: UniversalTy<'db>,
    ) -> &mut Option<UniversalElaboration<'db>> {
        let s = self.session();

        match universal {
            UniversalTy::Root(idx) => &mut self.universal_roots[idx].elaboration,
            UniversalTy::Projection(proj) => {
                &mut self.universal_projs[proj.r(s).cache_idx].elaboration
            }
        }
    }
}
