use crate::{
    semantic::{
        infer::{
            ClauseCx, ClauseFuel, ClauseImportEnv, ClauseObligation, GenericSubst, HrtbUniverse,
            ImportWfMode, InstantiatedTraitSpec, ObligationNotReady, ObligationResult,
            ObligationTermination, RePermissionFlags,
        },
        syntax::{
            AnyGeneric, DebruijnRelative, DebruijnTop, HrtbBinder, HrtbDebruijn, HrtbDebruijnDef,
            HrtbProjection, InferTyVar, InferTyVarSourceInfo, Re, RelationMode, TraitClause,
            TraitInstance, TraitParam, TraitSpec, Ty, TyFolder, TyFolderExt, TyFolderInfallibleExt,
            TyKind, TyOrRe, TyVisitor, TyVisitorInfallibleExt, UniversalReVarSourceInfo,
            UniversalTy, UniversalTyOrReRoot, UniversalTyProj, UniversalTyProjInner,
        },
    },
    utils::salsa::{ListIntern, ListInternExt, ValueIntern as _, ValueInternExt as _},
};
use balsa::Session;
use clay_core::FastHashMap;
use hashbrown::hash_map;
use std::{collections::VecDeque, convert::Infallible, num::NonZeroU32, ops::ControlFlow, rc::Rc};

// === Driver === //

#[derive(Debug, Clone)]
pub struct UniversalElaboration<'db> {
    pub re_representative: Re,
    pub hrtb_universals: FastHashMap<UniversalTyOrReRoot, HrtbDebruijnDef<'db>>,
    pub elaborated_clauses: Vec<ElaboratedClause<'db>>,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum ElaboratedClause<'db> {
    /// A clause which hasn't yet finished the elaboration process. If this clause is accepted, the
    /// selection fork must be rejected and the obligation must be deferred until the clause becomes
    /// `Ready`.
    NotReady {
        /// A partially elaborated clause which...
        ///
        /// - may contain `Unspecified` associated type parameters
        /// - may contain inference variables which haven't yet been solved
        /// - may contain temporary universals to fill in for HRTB variables; see `hrtb_universals`
        ///
        instantiated: TraitSpec<'db>,

        /// Associated types without equality constraints are instantiated to inference variables
        /// during elaboration so super-traits can have their parent inferences. These are unified
        /// with the fully-elaborated associated type upon transition to `Ready`. This field
        /// contains the temporary expansion we created for super-trait elaboration purposes.
        late_assoc_params: Rc<[Option<InferTyVar>]>,
    },

    /// A fully elaborated clause where...
    ///
    /// - all inference variables are resolved
    /// - the binder is properly covering the target
    /// - all associated types are properly merged
    ///
    /// The only job of the user is to instantiate `Unspecified` parameters and ensure that their
    /// direct clauses include the trait's base clauses.
    Ready(HrtbBinder<'db>),
}

impl<'db> ClauseCx<'db, '_> {
    pub fn elaborate_universal_or_request(
        &mut self,
        universal: UniversalTy<'db>,
    ) -> ObligationResult<'db, UniversalElaboration<'db>> {
        if let Some(cached) = self.universal_ty_elaboration_state(universal).cloned() {
            Ok(cached)
        } else {
            Err(ObligationNotReady::RequestMissingElaboration(universal))
        }
    }

    pub fn elaborate_universal_immediately(
        &mut self,
        universal: UniversalTy<'db>,
    ) -> UniversalElaboration<'db> {
        let s = self.session();

        // See whether this universal variable has been elaborated yet.
        if let Some(cached) = self.universal_ty_elaboration_state(universal).cloned() {
            return cached;
        }

        // If not, elaborate the clause list into its `NotReady` form.
        let var_universe = self.lookup_universal_ty_hrtb_universe(universal).clone();
        let re_representative =
            self.fresh_re_universal(UniversalReVarSourceInfo::UniversalTyRepr(universal));

        match universal {
            UniversalTy::Root(_) => {
                // (no intrinsic minimum lifetime)
            }
            UniversalTy::Projection(proj) => {
                // Since there is no user-mentionable bottom region, projections can only live as
                // short as the shortest lifetime passed to them. This is what the `glb` of the
                // projection's mentioned types (including the implicit `Self`, which must mention
                // all `impl` parameters) gives us.

                let UniversalTyProjInner {
                    target,
                    as_spec,
                    assoc_idx: _,
                    cache_idx: _,
                } = *proj.r(s);

                // We can't just make it outlive the `proj` itself because we're building that
                // representative right now, lol.
                let outlives_comps = [TyOrRe::Ty(TyKind::Universal(target).intern(s))]
                    .into_iter()
                    .chain(as_spec.params.r(s).iter().filter_map(|&param| match param {
                        TraitParam::Equals(term) => Some(term),
                        TraitParam::Unspecified(_) => None,
                    }))
                    .intern_iter(s);

                self.permit_general_outlives(
                    RelationMode::LhsOntoRhs,
                    RePermissionFlags::IDEALIZE_RHS,
                    TyOrRe::Re(re_representative).intern_single(s),
                    outlives_comps,
                );
            }
        }

        let mut elaborated_clauses = Vec::new();
        let mut hrtb_universals = FastHashMap::default();

        let mut queue = self
            .direct_ty_universal_clauses_possibly_floating(universal)
            .r(s)
            .iter()
            .copied()
            .collect::<VecDeque<_>>();

        while let Some(target) = queue.pop_front() {
            // Handle the simple outlives case.
            let binder = match target {
                TraitClause::Outlives(outlive_dir, outlive) => {
                    self.permit_outlives(
                        outlive_dir.to_mode(),
                        RePermissionFlags::IDEALIZE_RHS,
                        re_representative,
                        outlive,
                    );
                    continue;
                }
                TraitClause::Trait(binder) => binder,
            };

            // Otherwise, instantiate the clause and push its elaboration.
            let InstantiatedTraitSpec {
                spec: instantiated,
                params: hrtbs_as_universals,
                mapped_binder_defs: binder_defs_as_universals,
            } = self
                .instantiate_hrtb_universal(ClauseFuel::new(), var_universe.clone(), binder)
                // TODO
                .report_delay_bug();

            let mut late_assoc_params = Vec::new();

            let instantiated_with_late = instantiated
                .params
                .r(s)
                .iter()
                .enumerate()
                .map(|(idx, &param)| {
                    let is_assoc = idx >= *instantiated.def.r(s).regular_generic_count as usize;

                    match param {
                        TraitParam::Equals(eq) => {
                            if is_assoc {
                                late_assoc_params.push(None);
                            }

                            eq
                        }
                        TraitParam::Unspecified(_spec) => {
                            let var = self.fresh_ty_infer_var(
                                var_universe.clone(),
                                InferTyVarSourceInfo::LateAssocElabPlaceholder,
                            );

                            debug_assert!(is_assoc);
                            late_assoc_params.push(Some(var));

                            TyOrRe::Ty(TyKind::InferVar(var).intern(s))
                        }
                    }
                })
                .intern_iter(s);

            elaborated_clauses.push(ElaboratedClause::NotReady {
                instantiated,
                late_assoc_params: Rc::from_iter(late_assoc_params),
            });

            // Record our HRTB universals so we can recover them.
            hrtb_universals.extend(
                hrtbs_as_universals
                    .r(s)
                    .iter()
                    .map(|&param| match param {
                        TyOrRe::Re(root) => UniversalTyOrReRoot::Re(root),
                        TyOrRe::Ty(ty)
                            if let TyKind::Universal(UniversalTy::Root(root)) = *ty.r(s) =>
                        {
                            UniversalTyOrReRoot::Ty(root)
                        }
                        _ => unreachable!(),
                    })
                    .zip(binder_defs_as_universals.r(s).iter().copied()),
            );

            // Explore and push on the elaborated super-trait constraints.
            let inherits = self
                .importer(
                    ClauseFuel::new(),
                    // Associated types vary in the same way as their parent generic.
                    var_universe.clone(),
                    ClauseImportEnv::new(
                        Some(TyKind::Universal(universal).intern(s)),
                        [GenericSubst::new(
                            *instantiated.def.r(s).generics,
                            instantiated_with_late,
                        )],
                    ),
                    ImportWfMode::ReportElsewhere,
                )
                .import_trait_clause_list(*instantiated.def.r(s).inherits)
                // TODO
                .report_delay_bug();

            queue.extend(inherits.r(s).iter().copied());
        }

        // Push an obligation to repeatedly poll for completion of `NotReady` clauses.
        let elaboration = UniversalElaboration {
            re_representative,
            hrtb_universals,
            elaborated_clauses,
        };

        *self.universal_ty_elaboration_state_mut(universal) = Some(elaboration.clone());

        self.push_obligation(ClauseObligation::PollElaboration { universal });

        elaboration
    }

    pub(super) fn run_poll_elaboration(
        &mut self,
        universal: UniversalTy<'db>,
    ) -> ObligationResult<'db> {
        fn elaborated_clauses<'db, 'a>(
            ccx: &'a mut ClauseCx<'db, '_>,
            universal: UniversalTy<'db>,
        ) -> &'a mut Vec<ElaboratedClause<'db>> {
            let Some(UniversalElaboration {
                re_representative: _,
                hrtb_universals: _,
                elaborated_clauses,
            }) = ccx.universal_ty_elaboration_state_mut(universal)
            else {
                unreachable!()
            };

            elaborated_clauses
        }

        let s = self.session();

        let universe = self.lookup_universal_ty_hrtb_universe(universal).clone();

        let mut made_progress = false;
        let mut next_clause_idx = 0usize;

        'readying_clauses: while next_clause_idx < elaborated_clauses(self, universal).len() {
            let curr_clause_idx = next_clause_idx;
            next_clause_idx += 1;

            let ElaboratedClause::NotReady {
                instantiated,
                late_assoc_params: ref instantiated_with_late,
            } = elaborated_clauses(self, universal)[curr_clause_idx]
            else {
                continue;
            };

            let instantiated_with_late = instantiated_with_late.clone();

            // First, ensure that `instantiated` has all its inference variables solved.
            let Ok(instantiated) = self
                .ucx()
                .fallible_substitutor()
                .fold_fallible(instantiated)
            else {
                continue;
            };

            // Next, let's build up a full context for all our clauses by considering subsequent
            // clauses.
            let instantiated = {
                let mut next_peer_idx = curr_clause_idx + 1;
                let mut merge_targets = Vec::new();

                let mut instantiated_merge_params = instantiated.params.r(s).to_vec();

                'scan_peers: while next_peer_idx < elaborated_clauses(self, universal).len() {
                    let curr_peer_idx = next_peer_idx;
                    next_peer_idx += 1;

                    let ElaboratedClause::NotReady {
                        instantiated: peer_instantiated,
                        late_assoc_params: _,
                    } = elaborated_clauses(self, universal)[curr_peer_idx]
                    else {
                        continue;
                    };

                    if peer_instantiated.def != instantiated.def {
                        continue;
                    }

                    // Skip peer clauses we couldn't possibly unify with.
                    let mut probe = self.clone();

                    for (&lhs, &rhs) in instantiated
                        .params
                        .r(s)
                        .iter()
                        .zip(peer_instantiated.params.r(s))
                        .take(*instantiated.def.r(s).regular_generic_count as usize)
                    {
                        let (TraitParam::Equals(lhs), TraitParam::Equals(rhs)) = (lhs, rhs) else {
                            unreachable!()
                        };

                        let (TyOrRe::Ty(lhs), TyOrRe::Ty(rhs)) = (lhs, rhs) else {
                            continue;
                        };

                        if probe
                            .unify_ty_and_ty(RelationMode::Equate, lhs, rhs)
                            .is_err()
                        {
                            continue 'scan_peers;
                        }
                    }

                    // If this peer clause isn't ready, we can't resolve the main clause.
                    if self
                        .ucx()
                        .fallible_substitutor()
                        .fold_fallible(instantiated)
                        .is_err()
                    {
                        continue 'readying_clauses;
                    }

                    // Otherwise, queue up a merge assuming no other clauses prevent it.
                    merge_targets.push(curr_peer_idx);
                }

                merge_targets.reverse();

                for merge_target_idx in merge_targets {
                    let ElaboratedClause::NotReady {
                        instantiated: merge_target,
                        late_assoc_params: _,
                    } = elaborated_clauses(self, universal)[merge_target_idx]
                    else {
                        unreachable!()
                    };

                    for (merge_into, &merge_from) in instantiated_merge_params
                        .iter_mut()
                        .zip(merge_target.params.r(s))
                        .skip(*instantiated.def.r(s).regular_generic_count as usize)
                    {
                        match (merge_into, merge_from) {
                            (TraitParam::Equals(_), _) => {
                                // (dropped)
                            }
                            (
                                merge_into @ TraitParam::Unspecified(_),
                                overriding_param @ TraitParam::Equals(_),
                            ) => {
                                *merge_into = overriding_param;
                            }
                            (
                                merge_into @ TraitParam::Unspecified(_),
                                TraitParam::Unspecified(rhs),
                            ) => {
                                let TraitParam::Unspecified(lhs) = *merge_into else {
                                    unreachable!()
                                };

                                *merge_into = TraitParam::Unspecified(lhs.chain(s, rhs));
                            }
                        }
                    }

                    elaborated_clauses(self, universal).remove(merge_target_idx);
                }

                TraitSpec {
                    def: instantiated.def,
                    params: ListIntern::new_slice(s, &instantiated_merge_params),
                }
            };

            // We have enough information to finish this clause. Convert it into its HRTB form and
            // mark it as done.
            made_progress = true;

            let finished_binder = self.hrtb_binder_from_elaboration_universals(
                universe.clone(),
                universal,
                instantiated,
            );

            if !self.is_hrtb_binder_from_elab_universals_covered(finished_binder) {
                // Discard the clause since it contains projections which cannot be effectively
                // covered by an HRTB binder.
                elaborated_clauses(self, universal).remove(curr_clause_idx);
                next_clause_idx -= 1;

                continue;
            }

            elaborated_clauses(self, universal)[curr_clause_idx] =
                ElaboratedClause::Ready(finished_binder);

            // Finally, unify `instantiated_with_late` with universals based off of HRTB temporary
            // universals so that super-traits can also begin being marked as done.
            {
                let regular_generic_count = *instantiated.def.r(s).regular_generic_count as usize;

                let instantiated = self.resolve_elaborated_universal_trait_spec(
                    ClauseFuel::new(),
                    &universe,
                    universal,
                    instantiated,
                );

                for (&late_init_to, &late_init_var) in instantiated
                    .params
                    .r(s)
                    .iter()
                    .skip(regular_generic_count)
                    .zip(instantiated_with_late.iter())
                {
                    let Some(late_init_var) = late_init_var else {
                        continue;
                    };

                    let TyOrRe::Ty(late_init_to) = late_init_to else {
                        unreachable!()
                    };

                    self.unify_ty_and_ty(
                        RelationMode::Equate,
                        TyKind::InferVar(late_init_var).intern(s),
                        late_init_to,
                    )
                    .unwrap()
                    .report_never();
                }
            }
        }

        match elaborated_clauses(self, universal)
            .iter()
            .all(|v| matches!(v, ElaboratedClause::Ready(_)))
        {
            true => Ok(ObligationTermination::Finished),
            false => Ok(ObligationTermination::CommitAndKeep { made_progress }),
        }
    }
}

// === HRTB universals to binder === //

impl<'db> ClauseCx<'db, '_> {
    pub fn hrtb_binder_from_elaboration_universals(
        &mut self,
        universe: HrtbUniverse,
        universal: UniversalTy<'db>,
        instantiated: TraitSpec<'db>,
    ) -> HrtbBinder<'db> {
        let s = self.session();

        let mut folder = HrtbReverseTranscriptase {
            ccx: self,
            universe,
            universal,
            infer_remapping: FastHashMap::default(),
            universal_root_to_debruijn: FastHashMap::default(),
            debruijn_defs_backward: Vec::new(),
        };

        let inner = folder.fold(instantiated);

        folder.debruijn_defs_backward.reverse();

        HrtbBinder {
            defs: ListIntern::new_slice(s, &folder.debruijn_defs_backward),
            inner,
        }
    }

    pub fn is_hrtb_binder_from_elab_universals_covered(&self, binder: HrtbBinder<'db>) -> bool {
        let s = self.session();

        let mut cover_visitor = HrtbCoverChecker {
            ccx: self,
            was_covered: (0..binder.defs.r(s).len()).map(|_| false).collect(),
            top: DebruijnTop::new(binder.defs.r(s).len()),
        };

        cover_visitor.visit(binder.inner);

        cover_visitor.was_covered.iter().all(|&v| v)
    }

    pub fn resolve_elaborated_universal_trait_spec(
        &mut self,
        fuel: ClauseFuel,
        universe: &HrtbUniverse,
        universal: UniversalTy<'db>,
        spec: TraitSpec<'db>,
    ) -> TraitInstance<'db> {
        let s = self.session();

        let instance = TraitInstance {
            def: spec.def,
            params: spec
                .params
                .r(s)
                .iter()
                .enumerate()
                .map(|(idx, &param)| match param {
                    TraitParam::Equals(v) => v,
                    TraitParam::Unspecified(_) => TyOrRe::Ty(
                        TyKind::Universal(
                            self.fresh_ty_universal_proj(universal, spec, idx as u32),
                        )
                        .intern(s),
                    ),
                })
                .intern_iter(s),
        };

        for ((&param, &instantiation), &generic) in spec
            .params
            .r(s)
            .iter()
            .zip(instance.params.r(s))
            .zip(&spec.def.r(s).generics.r(s).defs)
        {
            let TraitParam::Unspecified(extra_clauses) = param else {
                continue;
            };

            let TyOrRe::Ty(instantiation) = instantiation else {
                unreachable!()
            };

            let TyKind::Universal(instantiation) = *instantiation.r(s) else {
                unreachable!()
            };

            let AnyGeneric::Ty(generic) = generic else {
                unreachable!()
            };

            let base_clauses = self
                .importer(
                    fuel,
                    universe.clone(),
                    ClauseImportEnv::new(
                        Some(TyKind::Universal(universal).intern(s)),
                        [GenericSubst::new(*spec.def.r(s).generics, instance.params)],
                    ),
                    ImportWfMode::ReportElsewhere,
                )
                .import_trait_clause_list(*generic.r(s).clauses)
                .report_delay_bug();

            let clauses = extra_clauses.chain(s, base_clauses);

            self.init_ty_universal_direct_clauses(instantiation, clauses);
        }

        instance
    }
}

struct HrtbReverseTranscriptase<'db, 'a, 'b> {
    ccx: &'a mut ClauseCx<'db, 'b>,
    universe: HrtbUniverse,
    universal: UniversalTy<'db>,
    infer_remapping: FastHashMap<InferTyVar, InferTyVar>,
    universal_root_to_debruijn: FastHashMap<UniversalTyOrReRoot, u32>,
    debruijn_defs_backward: Vec<HrtbDebruijnDef<'db>>,
}

impl<'db> HrtbReverseTranscriptase<'db, '_, '_> {
    fn universal_to_hrtb_if_was_instantiated(
        &mut self,
        var: UniversalTyOrReRoot,
    ) -> Option<HrtbDebruijn> {
        let entry = match self.universal_root_to_debruijn.entry(var) {
            hash_map::Entry::Occupied(entry) => {
                let idx = *entry.into_mut();

                return Some(HrtbDebruijn(DebruijnRelative::new(
                    NonZeroU32::new(idx + 1).unwrap(),
                )));
            }
            hash_map::Entry::Vacant(entry) => entry,
        };

        let def_with_universals = self
            .ccx
            .universal_ty_elaboration_state(self.universal)
            .as_ref()
            .unwrap()
            .hrtb_universals
            .get(&var)
            .copied()?;

        let idx = self.debruijn_defs_backward.len() as u32;

        entry.insert(idx);

        let def_with_hrtbs = self.fold(def_with_universals);

        self.debruijn_defs_backward.push(def_with_hrtbs);

        Some(HrtbDebruijn(DebruijnRelative::new(
            NonZeroU32::new(idx + 1).unwrap(),
        )))
    }
}

impl<'db> TyFolder<'db> for HrtbReverseTranscriptase<'db, '_, '_> {
    type Error = Infallible;

    fn session(&self) -> &'db Session {
        self.ccx.session()
    }

    fn fold_re(&mut self, re: Re) -> Result<Re, Self::Error> {
        let Re::UniversalVar(universal) = re else {
            return Ok(re);
        };

        let Some(debruijn) = self.universal_to_hrtb_if_was_instantiated(UniversalTyOrReRoot::Re(
            Re::UniversalVar(universal),
        )) else {
            // Not an HRTB.
            return Ok(re);
        };

        Ok(Re::HrtbVar(debruijn))
    }

    fn fold_ty(&mut self, ty: Ty<'db>) -> Result<Ty<'db>, Self::Error> {
        let s = self.session();

        let ty = self.ccx.peel_ty_infer_var_without_poll(ty);

        let universal = match *ty.r(s) {
            TyKind::Universal(universal) => universal,
            TyKind::InferVar(var) => {
                let var = *self.infer_remapping.entry(var).or_insert_with(|| {
                    // Ensures that unsolved inference variables belong in the right universe for
                    // not-ready obligation checks.
                    self.ccx.fresh_ty_infer_var(
                        self.universe.clone(),
                        InferTyVarSourceInfo::LateAssocElabPlaceholder,
                    )
                });

                return Ok(TyKind::InferVar(var).intern(s));
            }
            _ => {
                return Ok(self.super_(ty));
            }
        };

        match universal {
            UniversalTy::Root(root) => {
                let Some(debruijn) =
                    self.universal_to_hrtb_if_was_instantiated(UniversalTyOrReRoot::Ty(root))
                else {
                    // Not an HRTB.
                    return Ok(TyKind::Universal(universal).intern(s));
                };

                Ok(TyKind::HrtbVar(debruijn).intern(s))
            }
            UniversalTy::Projection(proj) => {
                let UniversalTyProjInner {
                    target,
                    as_spec,
                    assoc_idx,
                    cache_idx: _,
                } = *proj.r(s);

                let target = self.fold(TyKind::Universal(target).intern(s));
                let as_spec = self.fold(as_spec);

                Ok(TyKind::HrtbProjection(HrtbProjection {
                    target: target,
                    spec: as_spec,
                    assoc_idx,
                })
                .intern(s))
            }
        }
    }

    fn fold_universal(&mut self, _ty: UniversalTy<'db>) -> Result<UniversalTy<'db>, Self::Error> {
        unreachable!()
    }

    fn fold_universal_proj(
        &mut self,
        _projection: UniversalTyProj<'db>,
    ) -> Result<UniversalTyProj<'db>, Self::Error> {
        unreachable!()
    }
}

struct HrtbCoverChecker<'db, 'a> {
    ccx: &'a ClauseCx<'db, 'a>,
    was_covered: Vec<bool>,
    top: DebruijnTop,
}

impl HrtbCoverChecker<'_, '_> {
    fn visit_debruijn(&mut self, var: HrtbDebruijn) {
        if let Some(status) = self
            .was_covered
            .get_mut(self.top.lookup_relative(var.0).index())
        {
            *status = true;
        }
    }
}

impl<'db> TyVisitor<'db> for HrtbCoverChecker<'db, '_> {
    type Break = Infallible;

    fn session(&self) -> &'db Session {
        self.ccx.session()
    }

    fn visit_hrtb_binder(&mut self, binder: HrtbBinder<'db>) -> ControlFlow<Self::Break> {
        let s = self.session();

        let range = self.top.move_inwards_by(binder.defs.r(s).len());
        self.visit(binder.inner);
        self.top.move_outwards_by(range.len());

        ControlFlow::Continue(())
    }

    fn visit_re(&mut self, re: Re) -> ControlFlow<Self::Break> {
        if let Re::HrtbVar(var) = re {
            self.visit_debruijn(var);
        }

        ControlFlow::Continue(())
    }

    fn visit_ty(&mut self, ty: Ty<'db>) -> ControlFlow<Self::Break> {
        let s = self.session();
        let ty = self.ccx.peel_ty_infer_var_without_poll(ty);

        self.walk(ty);

        if let TyKind::HrtbVar(var) = *ty.r(s) {
            self.visit_debruijn(var);
        }

        ControlFlow::Continue(())
    }

    fn visit_hrtb_projection(
        &mut self,
        _projection: HrtbProjection<'db>,
    ) -> ControlFlow<Self::Break> {
        // (ignore `projection` since it doesn't contribute to cover)

        ControlFlow::Continue(())
    }
}
