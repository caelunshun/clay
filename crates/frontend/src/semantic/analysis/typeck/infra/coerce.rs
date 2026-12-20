use crate::{
    semantic::{
        analysis::typeck::{driver::BodyCtxt, infra::deref::attempt_deref_clobber_obligations},
        infer::{ClauseCx, ClauseFuel, HrtbUniverse, SpannedError},
    },
    syntax::{
        func::{Divergence, DivergenceAnd, DivergenceJoin, HirExpr, TyAndDivergence},
        types::{
            InferTyVarSourceInfo, Mutability, Re, RelationMode, SimpleTyKind, TraitClauseList,
            TraitParam, TraitSpec, Ty, TyKind, TyOrRe,
        },
    },
    utils::salsa::{ListInternExt as _, ValueIntern as _, ValueInternExt as _},
};
use balsa::Obj;
use smallvec::{SmallVec, smallvec};
use std::cmp::Ordering;

// === BodyCtxt === //

impl BodyCtxt<'_, '_> {
    pub fn check_expr(&mut self, expr: Obj<HirExpr>, demand: Option<Ty>) -> TyAndDivergence {
        match demand {
            Some(demand) => self.check_expr_demand(expr, demand),
            None => self.check_expr_inner(expr, None),
        }
    }

    pub fn check_exprs(
        &mut self,
        exprs: impl IntoIterator<Item = Obj<HirExpr>>,
        join: DivergenceJoin,
        demand: Option<Ty>,
    ) -> TyAndDivergence {
        match demand {
            Some(demand) => self.check_exprs_demand(exprs, join, demand),
            None => self.check_exprs_equate(exprs, join),
        }
    }

    pub fn check_exprs_equate(
        &mut self,
        exprs: impl IntoIterator<Item = Obj<HirExpr>>,
        join: DivergenceJoin,
    ) -> TyAndDivergence {
        let mut divergence = join.default_divergence();

        let exprs = exprs
            .into_iter()
            .map(|expr| {
                let actual = self
                    .check_expr_inner(expr, None)
                    .join(join, &mut divergence);
                (expr, actual)
            })
            .collect::<Vec<_>>();

        // Compute GLB
        let (&(_first_expr, first_actual), other) = exprs.split_first().unwrap();

        self.ccx_mut().poll_obligations();
        let mut glb = CoercionPossibility::new(self, first_actual);

        for &(_other_expr, other_actual) in other {
            glb.merge(CoercionPossibility::new(self, other_actual));
        }

        let glb = glb.resolve(self);

        // Apply coercion
        let output = self.apply_coercions(&exprs, glb);

        TyAndDivergence::new(output, divergence)
    }

    pub fn check_exprs_demand(
        &mut self,
        exprs: impl IntoIterator<Item = Obj<HirExpr>>,
        join: DivergenceJoin,
        demand: Ty,
    ) -> DivergenceAnd<Ty> {
        let mut divergence = join.default_divergence();

        for expr in exprs {
            self.check_expr_demand(expr, demand)
                .join(join, &mut divergence);
        }

        TyAndDivergence::new(demand, divergence)
    }

    pub fn check_expr_demand(&mut self, expr: Obj<HirExpr>, demand: Ty) -> TyAndDivergence {
        let s = self.session();
        let mut divergence = Divergence::MayDiverge;

        let actual = self
            .check_expr_inner(expr, Some(demand))
            .and_do(&mut divergence);
        let target = CoercionPossibility::new(self, demand).resolve(self);
        let out_ty = self.apply_coercions(&[(expr, actual)], target);

        self.ccx_mut()
            .oblige_ty_unifies_ty(RelationMode::Equate, out_ty, demand)
            // TODO
            .map({
                let span = expr.r(s).span;
                move |_ccx, error| SpannedError(span, error)
            })
            .report_loud();

        TyAndDivergence::new(demand, divergence)
    }

    fn apply_coercions(&mut self, exprs: &[(Obj<HirExpr>, Ty)], target: CoercionResolution) -> Ty {
        let s = self.session();
        let lang_items = self.lang_items();

        match target {
            CoercionResolution::Solid(solid) => {
                for &(expr, actual) in exprs {
                    let actual = self.ccx_mut().peel_ty_infer_var_after_poll(actual);

                    if let TyKind::Simple(SimpleTyKind::Never) = actual.r(s) {
                        continue;
                    }

                    self.ccx_mut()
                        .oblige_ty_unifies_ty(RelationMode::Equate, actual, solid)
                        // TODO
                        .map({
                            let span = expr.r(s).span;
                            move |_ccx, error| SpannedError(span, error)
                        })
                        .report_loud();
                }

                solid
            }
            CoercionResolution::ThinReference {
                to_muta,
                deref_steps,
            } => {
                let unify_ty = self
                    .ccx_mut()
                    .fresh_ty_infer(HrtbUniverse::ROOT, InferTyVarSourceInfo::UnifyHelper);

                let mut deref_steps = deref_steps.iter();

                for &(expr, actual) in exprs {
                    let actual = self.ccx_mut().peel_ty_infer_var_after_poll(actual);

                    let output_ty = match CoercionPossibility::new(self, actual) {
                        CoercionPossibility::Solid(_) | CoercionPossibility::WideReference(_) => {
                            // Preserve the existing type.
                            if let TyKind::Simple(SimpleTyKind::Never) = actual.r(s) {
                                continue;
                            }

                            actual
                        }
                        CoercionPossibility::ThinReference(_) => 'coerce: {
                            let deref_step_count = *deref_steps.next().unwrap();

                            let TyKind::Reference(_re, from_muta, mut output_pointee) =
                                *actual.r(s)
                            else {
                                unreachable!()
                            };

                            if to_muta > from_muta {
                                break 'coerce actual;
                            }

                            for _ in 0..deref_step_count {
                                let next_output = self.ccx_mut().fresh_ty_infer(
                                    HrtbUniverse::ROOT,
                                    InferTyVarSourceInfo::UnifyHelper,
                                );

                                self.ccx_mut()
                                    .oblige_ty_meets_trait_instantiated(
                                        ClauseFuel::fresh(),
                                        HrtbUniverse::ROOT,
                                        output_pointee,
                                        TraitSpec {
                                            def: lang_items.deref_trait().unwrap(),
                                            params: TraitParam::Equals(TyOrRe::Ty(next_output))
                                                .intern_single(s),
                                        },
                                    )
                                    // TODO
                                    .map({
                                        let span = expr.r(s).span;
                                        move |_ccx, error| SpannedError(span, error)
                                    })
                                    .report_loud();

                                output_pointee = next_output;
                            }

                            TyKind::Reference(Re::ERASED, to_muta, output_pointee).intern(s)
                        }
                    };

                    self.ccx_mut()
                        .oblige_ty_unifies_ty(RelationMode::Equate, output_ty, unify_ty)
                        // TODO
                        .map({
                            let span = expr.r(s).span;
                            move |_ccx, error| SpannedError(span, error)
                        })
                        .report_loud();
                }

                unify_ty
            }
            CoercionResolution::WideReference {
                to_muta,
                to_clauses,
            } => {
                for &(expr, actual) in exprs {
                    let actual = self.ccx_mut().peel_ty_infer_var_after_poll(actual);

                    if let TyKind::Simple(SimpleTyKind::Never) = actual.r(s) {
                        continue;
                    }

                    self.ccx_mut()
                        .oblige_ty_meets_clauses(
                            ClauseFuel::fresh(),
                            HrtbUniverse::ROOT_REF,
                            actual,
                            to_clauses,
                        )
                        // TODO
                        .map({
                            let span = expr.r(s).span;
                            move |_ccx, error| SpannedError(span, error)
                        })
                        .report_loud();
                }

                TyKind::Trait(Re::ERASED, to_muta, to_clauses).intern(s)
            }
        }
    }
}

// === CoercionTarget === //

#[derive(Debug, Clone)]
enum CoercionPossibility {
    Solid(Ty),
    ThinReference(SmallVec<[Ty; 2]>),
    WideReference(Ty),
}

impl CoercionPossibility {
    fn new(bcx: &mut BodyCtxt<'_, '_>, ty: Ty) -> Self {
        let s = bcx.session();

        let ty = bcx.ccx_mut().peel_ty_infer_var_after_poll(ty);

        match *ty.r(s) {
            TyKind::HrtbVar(_) | TyKind::HrtbProjection(_) => {
                unreachable!()
            }

            TyKind::Simple(_)
            | TyKind::Adt(_)
            | TyKind::Tuple(_)
            | TyKind::FnDef(_)
            | TyKind::InferVar(_)
            | TyKind::Universal(_)
            | TyKind::Error(_) => Self::Solid(ty),

            TyKind::Reference(_, _, _) => Self::ThinReference(smallvec![ty]),
            TyKind::Trait(_, _, _) => Self::WideReference(ty),
        }
    }

    fn level(&self) -> u8 {
        match self {
            CoercionPossibility::Solid(_) => 0,
            CoercionPossibility::ThinReference(_) => 1,
            CoercionPossibility::WideReference(_) => 2,
        }
    }

    fn merge(&mut self, other: CoercionPossibility) {
        match self.level().cmp(&other.level()) {
            Ordering::Less => {
                *self = other;
            }
            Ordering::Greater => {
                // (keep the current target)
            }
            Ordering::Equal => match (self, other) {
                (CoercionPossibility::Solid(_), CoercionPossibility::Solid(_))
                | (CoercionPossibility::WideReference(_), CoercionPossibility::WideReference(_)) => {
                    // (prefer earlier choice)
                }
                (
                    CoercionPossibility::ThinReference(lhs),
                    CoercionPossibility::ThinReference(rhs),
                ) => {
                    lhs.extend(rhs);
                }
                _ => unreachable!(),
            },
        }
    }

    fn resolve(self, bcx: &BodyCtxt<'_, '_>) -> CoercionResolution {
        let s = bcx.session();

        match self {
            CoercionPossibility::Solid(ty) => CoercionResolution::Solid(ty),
            CoercionPossibility::ThinReference(refs) => {
                let refs = refs.iter().map(|&ty| match *ty.r(s) {
                    TyKind::Reference(_, muta, pointee) => (muta, pointee),
                    _ => unreachable!(),
                });

                let to_muta = refs.clone().map(|v| v.0).min().unwrap();

                let deref_steps = compute_deref_glb(
                    bcx.ccx(),
                    &refs
                        .clone()
                        .map(|(_muta, pointee)| pointee)
                        .collect::<Vec<_>>(),
                );

                CoercionResolution::ThinReference {
                    to_muta,
                    deref_steps,
                }
            }
            CoercionPossibility::WideReference(ty) => {
                let TyKind::Trait(_, to_muta, to_clauses) = *ty.r(s) else {
                    unreachable!()
                };

                CoercionResolution::WideReference {
                    to_muta,
                    to_clauses,
                }
            }
        }
    }
}

// === Deref Chains === //

fn compute_deref_glb(ccx: &ClauseCx<'_>, pointees: &[Ty]) -> Vec<u32> {
    compute_deref_glb_clobber_obligations(&mut ccx.clone(), pointees)
}

fn compute_deref_glb_clobber_obligations(ccx: &mut ClauseCx<'_>, pointees: &[Ty]) -> Vec<u32> {
    let chains = pointees
        .iter()
        .map(|&origin| compute_deref_chain_clobber_obligations(ccx, origin))
        .collect::<Vec<_>>();

    let mut chain_iters = chains.iter().map(|v| v.iter().rev()).collect::<Vec<_>>();

    let (first_chain, other_chains) = chain_iters.split_first_mut().unwrap();

    // If these elements truly had a GLB, they'd have a shared lower bound at the end of the
    // list. We can simply work backwards from that shared lower bound until we find the last
    // element for which all elements are unifiable, at which point, we'd have found our GLB.
    let mut glb_offset_from_back = -1isize;

    'outer: for &first in first_chain {
        for other in &mut *other_chains {
            let Some(other) = other.next() else {
                // We've reached our GLB.
                break 'outer;
            };

            if ccx
                .clone()
                .unify_ty_and_ty(RelationMode::Equate, first, *other)
                .is_err()
            {
                // We've reached our GLB.
                break 'outer;
            }
        }

        glb_offset_from_back += 1;
    }

    if glb_offset_from_back == -1 {
        // There is no GLB. Don't perform any dereferences.
        return vec![0; pointees.len()];
    }

    chains
        .iter()
        .map(|chain| chain.len() - glb_offset_from_back as usize - 1)
        .map(|v| v as u32)
        .collect::<Vec<_>>()
}

fn compute_deref_chain_clobber_obligations(
    ccx: &mut ClauseCx<'_>,
    mut curr: Ty,
) -> SmallVec<[Ty; 2]> {
    let mut accum = smallvec![curr];

    while let Some(next) = attempt_deref_clobber_obligations(ccx, curr) {
        accum.push(next);
        curr = next;
    }

    accum
}

#[derive(Debug, Clone)]
enum CoercionResolution {
    Solid(Ty),
    ThinReference {
        to_muta: Mutability,
        deref_steps: Vec<u32>,
    },
    WideReference {
        to_muta: Mutability,
        to_clauses: TraitClauseList,
    },
}
