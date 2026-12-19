use crate::{
    semantic::{
        analysis::typeck::{driver::BodyCtxt, infra::confirm::ThirExprConfirmedWithTy},
        infer::{ClauseFuel, HrtbUniverse, SpannedError},
        syntax::{
            Divergence, DivergenceJoin, HirBlock, HirExpr, HirExprKind, HirPat,
            InferTyVarSourceInfo, SimpleTyKind, ThirBlock, ThirBlockTrailing, ThirExpr,
            ThirExprKind, ThirStmt, TraitParam, TraitSpec, Ty, TyKind, TyOrRe,
        },
    },
    utils::salsa::{ListIntern, ListInternExt as _, ValueInternExt as _},
};
use balsa::{LateInit, Obj, ObjPointee as _};

// === If Expressions === //

impl BodyCtxt<'_, '_> {
    pub fn check_expr_if(
        &mut self,
        expr: Obj<HirExpr>,
        demand: Option<Ty>,
        divergence: &mut Divergence,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();

        let chain = self.flatten_if_else_chain(expr);
        assert!(!chain.if_branches.is_empty());

        // Check conditions
        for branch in &chain.if_branches {
            self.check_expr_demand(branch.cond, TyKind::Simple(SimpleTyKind::Bool).intern(s))
                .and_do(divergence);
        }

        // Check branch type
        let ty = if chain.else_branch.is_some() {
            self.check_exprs(chain.all_branches(), DivergenceJoin::Choice, demand)
                .and_do(divergence)
        } else {
            self.check_exprs_demand(
                chain.all_branches(),
                DivergenceJoin::Choice,
                TyKind::Tuple(ListIntern::new_empty(s)).intern(s),
            )
            .and_do(divergence)
        };

        // Confirm all conditionals.
        for branch in chain.if_branches {
            self.put_thir_expr(branch.whole_expr, ty, move |bcx| ThirExprKind::If {
                cond: bcx.confirm_thir_expr_post(branch.cond),
                truthy: bcx.confirm_thir_expr_post(branch.if_truthy),
                falsy: bcx.confirm_opt_thir_expr_post(branch.if_falsy),
            });
        }

        ThirExprConfirmedWithTy { expr, ty }
    }

    fn flatten_if_else_chain(&mut self, mut expr: Obj<HirExpr>) -> HirIfElseChain {
        let s = self.session();

        let mut if_branches = Vec::new();

        loop {
            let HirExprKind::If {
                cond,
                truthy,
                falsy,
            } = *expr.r(s).kind
            else {
                return HirIfElseChain {
                    if_branches,
                    else_branch: Some(expr),
                };
            };

            if_branches.push(HirIfBranch {
                whole_expr: expr,
                cond,
                if_truthy: truthy,
                if_falsy: falsy,
            });

            let Some(falsy) = falsy else {
                return HirIfElseChain {
                    if_branches,
                    else_branch: None,
                };
            };

            expr = falsy;
        }
    }
}

#[derive(Clone)]
pub struct HirIfElseChain {
    pub if_branches: Vec<HirIfBranch>,
    pub else_branch: Option<Obj<HirExpr>>,
}

#[derive(Copy, Clone)]
pub struct HirIfBranch {
    pub whole_expr: Obj<HirExpr>,
    pub cond: Obj<HirExpr>,
    pub if_truthy: Obj<HirExpr>,
    pub if_falsy: Option<Obj<HirExpr>>,
}

impl HirIfElseChain {
    pub fn all_branches(&self) -> impl Iterator<Item = Obj<HirExpr>> {
        self.if_branches
            .iter()
            .map(|v| v.if_truthy)
            .chain(self.else_branch)
    }
}

// === Loop Expressions === //

impl BodyCtxt<'_, '_> {
    pub fn check_expr_while(
        &mut self,
        expr: Obj<HirExpr>,
        cond: Obj<HirExpr>,
        block: Obj<HirBlock>,
        divergence: &mut Divergence,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();

        self.check_expr_demand(cond, TyKind::Simple(SimpleTyKind::Bool).intern(s))
            .and_do(divergence);

        self.check_block_no_trailing(block);

        let ty = TyKind::Tuple(ListIntern::new_empty(s)).intern(s);

        self.put_thir_expr(expr, ty, move |bcx| {
            let s = bcx.session();
            let builder = bcx.thir_builder();

            let span = expr.r(s).span;

            let unit_ty = bcx.ccx_mut().export(
                span,
                TyKind::Tuple(ListIntern::new_empty(s)).intern::<Ty>(s),
            );

            ThirExprKind::Loop(
                ThirBlock {
                    span,
                    stmts: [ThirStmt::Expr(
                        ThirExpr {
                            span,
                            ty: unit_ty,
                            kind: LateInit::new(ThirExprKind::If {
                                cond: bcx.confirm_thir_expr_post(cond),
                                truthy: ThirExpr {
                                    span,
                                    ty: unit_ty,
                                    kind: LateInit::new(ThirExprKind::Block(
                                        ThirBlock {
                                            span: block.r(s).span,
                                            stmts: bcx.create_thir_block_stmts(block),
                                            last_expr: ThirBlockTrailing::Present(
                                                bcx.create_thir_unit_ctor(block.r(s).span),
                                            ),
                                        }
                                        .alloc_obj(builder),
                                    )),
                                }
                                .alloc_obj(builder),
                                falsy: Some(
                                    ThirExpr {
                                        span,
                                        ty: bcx.ccx_mut().export(
                                            span,
                                            TyKind::Simple(SimpleTyKind::Never).intern::<Ty>(s),
                                        ),
                                        kind: LateInit::new(ThirExprKind::Break(
                                            bcx.confirm_thir_expr_post(expr),
                                            bcx.create_thir_unit_ctor(span),
                                        )),
                                    }
                                    .alloc_obj(builder),
                                ),
                            }),
                        }
                        .alloc_obj(builder),
                    )]
                    .into(),
                    last_expr: ThirBlockTrailing::MissingNotApplicable,
                }
                .alloc_obj(builder),
            )
        })
    }

    pub fn check_expr_for(
        &mut self,
        expr: Obj<HirExpr>,
        pat: Obj<HirPat>,
        iter: Obj<HirExpr>,
        body: Obj<HirBlock>,
        divergence: &mut Divergence,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();
        let lang_items = self.lang_items();

        let iter_ty = self.check_expr(iter, None).and_do(divergence);
        let elem_ty = self.ccx_mut().fresh_ty_infer(
            HrtbUniverse::ROOT,
            InferTyVarSourceInfo::ForLoopElem {
                span: pat.r(s).span,
            },
        );
        let into_iter_trait = lang_items.into_iterator_trait().unwrap();

        self.ccx_mut()
            .oblige_ty_meets_trait_instantiated(
                ClauseFuel::new(),
                HrtbUniverse::ROOT,
                iter_ty,
                TraitSpec {
                    def: into_iter_trait,
                    params: [
                        TraitParam::Unspecified(ListIntern::new_empty(s)),
                        TraitParam::Equals(TyOrRe::Ty(elem_ty)),
                    ]
                    .intern_iter(s),
                },
            )
            // TODO
            .map({
                let span = iter.r(s).span;
                move |_ccx, error| SpannedError(span, error)
            })
            .report_loud();

        self.check_pat_demand(pat, elem_ty, None);

        self.check_block_no_trailing(body);

        let ty = TyKind::Tuple(ListIntern::new_empty(s)).intern(s);

        self.put_thir_expr(expr, ty, |bcx| todo!())
    }
}
