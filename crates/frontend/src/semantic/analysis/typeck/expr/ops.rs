use crate::{
    base::{Diag, Span},
    semantic::{
        analysis::typeck::{driver::BodyCtxt, infra::confirm::ThirExprConfirmedWithTy},
        infer::{
            ClauseCx, ClauseFuel, ClausePrettyFmtOpts, HrtbUniverse, SpannedError, ToDebugTree as _,
        },
    },
    symbol,
    syntax::{
        ast::{
            AstAssignOpKind, AstBinOpKind, AstBinOpSpanned, AstLit, AstUnOpKind, Ident,
            IntegralKind, NumLitBase, TokenNumLitKind,
        },
        defs::{FnIdMethodIdx, TraitId},
        func::{
            Divergence, HirExpr, LocalNameIdent, ThirBlock, ThirBlockTrailing, ThirExpr,
            ThirExprKind, ThirLetStmt, ThirLocal, ThirStmt,
        },
        types::{
            FloatKind, FnInstanceInner, FnOwner, InferTyVarSourceInfo, IntKind, Mutability, Re,
            RelationMode, SimpleTyKind, SimpleTySet, TraitParam, TraitSpec, Ty, TyKind, TyOrRe,
        },
    },
    utils::salsa::{ListIntern, ListInternExt, ValueIntern as _, ValueInternExt as _},
};
use balsa::{LateInit, Obj, ObjPointee as _, ObjPtrIterExt};

// === BodyCtxt === //

impl BodyCtxt<'_, '_> {
    pub fn check_expr_inner_lit(
        &mut self,
        expr: Obj<HirExpr>,
        lit: AstLit,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();

        let ty = match lit {
            AstLit::Number(lit) => {
                let constraints = match lit.kind {
                    // Has suffix
                    TokenNumLitKind::Integral {
                        base: _,
                        value: _,
                        suffix: Some(suffix),
                    } => match suffix {
                        IntegralKind::Int(IntKind::S8) => SimpleTySet::I8,
                        IntegralKind::Uint(IntKind::S8) => SimpleTySet::U8,
                        IntegralKind::Int(IntKind::S16) => SimpleTySet::I16,
                        IntegralKind::Uint(IntKind::S16) => SimpleTySet::U16,
                        IntegralKind::Int(IntKind::S32) => SimpleTySet::I32,
                        IntegralKind::Uint(IntKind::S32) => SimpleTySet::U32,
                        IntegralKind::Int(IntKind::S64) => SimpleTySet::I64,
                        IntegralKind::Uint(IntKind::S64) => SimpleTySet::U64,
                        IntegralKind::Float(FloatKind::S32) => SimpleTySet::F32,
                        IntegralKind::Float(FloatKind::S64) => SimpleTySet::F64,
                    },
                    TokenNumLitKind::Floating {
                        int_part: _,
                        dec_part: _,
                        exp_part: _,
                        suffix: Some(suffix),
                    } => match suffix {
                        FloatKind::S32 => SimpleTySet::F32,
                        FloatKind::S64 => SimpleTySet::F64,
                    },

                    // No suffix.
                    TokenNumLitKind::Integral {
                        base: NumLitBase::Decimal,
                        value: _,
                        suffix: None,
                    } => SimpleTySet::NUM,
                    TokenNumLitKind::Integral {
                        base: NumLitBase::Binary | NumLitBase::Hexadecimal | NumLitBase::Octal,
                        value: _,
                        suffix: None,
                    } => SimpleTySet::INT,
                    TokenNumLitKind::Floating {
                        int_part: _,
                        dec_part: _,
                        exp_part: _,
                        suffix: None,
                    } => SimpleTySet::FLOAT,
                };

                let var = self.ccx.fresh_ty_infer_var_restricted(
                    HrtbUniverse::ROOT,
                    InferTyVarSourceInfo::Literal { span: lit.span },
                    constraints,
                );
                self.register_infer_with_fallback(var);
                TyKind::InferVar(var).intern(s)
            }
            AstLit::Char(_) => TyKind::Simple(SimpleTyKind::Char).intern(s),
            AstLit::String(_) => TyKind::Simple(SimpleTyKind::Str).intern(s),
            AstLit::Bool(_) => TyKind::Simple(SimpleTyKind::Bool).intern(s),
        };

        self.put_thir_expr(expr, ty, move |_bcx| ThirExprKind::CreateLiteral(lit))
    }

    pub fn check_expr_inner_bin_op(
        &mut self,
        expr: Obj<HirExpr>,
        kind: AstBinOpSpanned,
        lhs_expr: Obj<HirExpr>,
        rhs_expr: Obj<HirExpr>,
        divergence: &mut Divergence,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();

        let lhs = self.check_expr(lhs_expr, None).and_do(divergence);
        let rhs = self.check_expr(rhs_expr, None).and_do(divergence);

        let kind_info = self.decode_bin_op_kind(kind.kind);

        // Attempt a primitive operation.
        let overload = 'try_prim_before_overload: {
            // We don't do `with_silent` but that's okay because we never poll this context until
            // accepted.
            let mut prim_fork = self.ccx().clone();

            let lhs = peel_ref_for_prim_op(&mut prim_fork, lhs);
            let rhs = peel_ref_for_prim_op(&mut prim_fork, rhs);

            if let Err(err) = prim_fork.unify_ty_and_simple_set(lhs, kind_info.lhs) {
                if let Some(overload) = kind_info.overload {
                    break 'try_prim_before_overload overload;
                }

                // TODO
                return self.put_thir_expr_err(
                    expr,
                    Diag::anon_err(
                        SpannedError(lhs_expr.r(s).span, err)
                            .to_debug_tree(&self.ccx().pretty(ClausePrettyFmtOpts::default())),
                    )
                    .emit(),
                );
            }

            match kind_info.rhs {
                EquateOrSet::EqualsLhs => {
                    match prim_fork.unify_ty_and_ty(RelationMode::Equate, lhs, rhs) {
                        Ok(promise) => {
                            promise.report_loud();
                        }
                        Err(err) => {
                            if let Some(overload) = kind_info.overload {
                                break 'try_prim_before_overload overload;
                            }

                            // TODO
                            return self.put_thir_expr_err(
                                expr,
                                Diag::anon_err(
                                    SpannedError(rhs_expr.r(s).span, *err).to_debug_tree(
                                        &self.ccx().pretty(ClausePrettyFmtOpts::default()),
                                    ),
                                )
                                .emit(),
                            );
                        }
                    }
                }
                EquateOrSet::Unrelated(rhs_set) => {
                    if let Err(err) = prim_fork.unify_ty_and_simple_set(lhs, rhs_set) {
                        if let Some(overload) = kind_info.overload {
                            break 'try_prim_before_overload overload;
                        }

                        // TODO
                        return self.put_thir_expr_err(
                            expr,
                            Diag::anon_err(
                                SpannedError(lhs_expr.r(s).span, err).to_debug_tree(
                                    &self.ccx().pretty(ClausePrettyFmtOpts::default()),
                                ),
                            )
                            .emit(),
                        );
                    }
                }
            }

            *self.ccx_mut() = prim_fork;

            let ty = match kind_info.out {
                EquateOrTy::EqualsLhs => lhs,
                EquateOrTy::Unrelated(ty) => ty,
            };

            return self.put_thir_expr(expr, ty, move |bcx| {
                ThirExprKind::PrimitiveBinOp(
                    kind.kind,
                    bcx.confirm_thir_expr_post(lhs_expr),
                    bcx.confirm_thir_expr_post(rhs_expr),
                )
            });
        };

        // Otherwise, attempt to perform an overloaded operation.
        let result_ty = self.ccx_mut().fresh_ty_infer(
            HrtbUniverse::ROOT,
            InferTyVarSourceInfo::OverloadedResult { span: kind.span },
        );

        self.ccx_mut()
            .oblige_ty_meets_trait_instantiated(
                ClauseFuel::fresh(),
                HrtbUniverse::ROOT,
                lhs,
                TraitSpec {
                    def: overload,
                    params: [
                        TraitParam::Equals(TyOrRe::Ty(rhs)),
                        TraitParam::Equals(TyOrRe::Ty(result_ty)),
                    ]
                    .intern_iter(s),
                },
            )
            // TODO
            .map({
                let span = expr.r(s).span;
                move |_ccx, error| SpannedError(span, error)
            })
            .report_loud();

        self.put_thir_expr(expr, result_ty, move |bcx| {
            let s = bcx.session();
            let builder = bcx.thir_builder();

            ThirExprKind::Call(
                ThirExpr {
                    span: expr.r(s).span,
                    ty: bcx.ccx_mut().export(
                        expr.r(s).span,
                        TyKind::FnDef(
                            FnInstanceInner {
                                owner: FnOwner::Trait {
                                    instance: TraitSpec {
                                        def: overload,
                                        params: [
                                            TraitParam::Equals(TyOrRe::Ty(rhs)),
                                            TraitParam::Equals(TyOrRe::Ty(result_ty)),
                                        ]
                                        .intern_iter(s),
                                    },
                                    self_ty: lhs,
                                    method: overload.method_at_idx(s, FnIdMethodIdx::from_usize(0)),
                                },
                                early_args: Some(ListIntern::new_empty(s)),
                            }
                            .intern(s),
                        )
                        .intern::<Ty>(s),
                    ),
                    kind: LateInit::new(ThirExprKind::CreateZst),
                }
                .alloc_obj(builder),
                [
                    bcx.confirm_thir_expr_post(lhs_expr),
                    bcx.confirm_thir_expr_post(rhs_expr),
                ]
                .alloc_ptr_objs(builder),
            )
        })
    }

    pub fn check_expr_inner_un_op(
        &mut self,
        expr: Obj<HirExpr>,
        kind: AstUnOpKind,
        lhs: Obj<HirExpr>,
        divergence: &mut Divergence,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();

        let lhs_ty = self.check_expr(lhs, None).and_do(divergence);

        let kind_info = self.decode_un_op_kind(kind);

        // Attempt a primitive operation.
        {
            let lhs_ty = peel_ref_for_prim_op(self.ccx_mut(), lhs_ty);

            if self
                .ccx_mut()
                .unify_ty_and_simple_set(lhs_ty, kind_info.lhs)
                .is_ok()
            {
                return self.put_thir_expr(expr, lhs_ty, move |bcx| {
                    ThirExprKind::PrimitiveUnOp(kind, bcx.confirm_thir_expr_post(lhs))
                });
            }
        }

        if kind == AstUnOpKind::Deref
            && let lhs_ty = self.ccx_mut().peel_ty_infer_var_after_poll(lhs_ty)
            && let TyKind::Reference(_re, _muta, pointee) = *lhs_ty.r(s)
        {
            return self.put_thir_expr(expr, pointee, move |bcx| {
                ThirExprKind::PrimitiveUnOp(kind, bcx.confirm_thir_expr_post(lhs))
            });
        }

        // Otherwise, attempt to perform an overloaded operation.
        let result_ty = self.ccx_mut().fresh_ty_infer(
            HrtbUniverse::ROOT,
            InferTyVarSourceInfo::OverloadedResult {
                span: expr.r(s).span,
            },
        );

        let op_trait_spec = TraitSpec {
            def: kind_info.overload.unwrap(),
            params: TraitParam::Equals(TyOrRe::Ty(result_ty)).intern_single(s),
        };

        self.ccx_mut()
            .oblige_ty_meets_trait_instantiated(
                ClauseFuel::fresh(),
                HrtbUniverse::ROOT,
                lhs_ty,
                op_trait_spec,
            )
            // TODO
            .map({
                let span = expr.r(s).span;

                move |_ccx, error| SpannedError(span, error)
            })
            .report_loud();

        self.put_thir_expr(expr, result_ty, move |bcx| {
            let s = bcx.session();
            let builder = bcx.thir_builder();

            let args = [bcx.confirm_thir_expr_post(lhs)];

            bcx.create_thir_instance_call(
                expr.r(s).span,
                FnInstanceInner {
                    owner: FnOwner::Trait {
                        instance: op_trait_spec,
                        self_ty: lhs_ty,
                        method: op_trait_spec
                            .def
                            .method_at_idx(s, FnIdMethodIdx::from_usize(0)),
                    },
                    early_args: None,
                }
                .intern(s),
                args.alloc_ptr_objs(builder),
            )
        })
    }

    pub fn check_expr_inner_assign_op(
        &mut self,
        expr: Obj<HirExpr>,
        kind: AstAssignOpKind,
        lhs_expr: Obj<HirExpr>,
        rhs_expr: Obj<HirExpr>,
        divergence: &mut Divergence,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();

        let lhs = self.check_expr(lhs_expr, None).and_do(divergence);
        let rhs = self.check_expr(rhs_expr, None).and_do(divergence);

        let kind_info = self.decode_assign_op_kind(kind);

        // Attempt a primitive operation.
        'try_prim: {
            // See above.
            let mut prim_fork = self.ccx().clone();

            let lhs = peel_ref_for_prim_op(&mut prim_fork, lhs);
            let rhs = peel_ref_for_prim_op(&mut prim_fork, rhs);

            if prim_fork
                .unify_ty_and_simple_set(lhs, kind_info.lhs)
                .is_err()
            {
                break 'try_prim;
            }

            match kind_info.rhs {
                EquateOrSet::EqualsLhs => {
                    match prim_fork.unify_ty_and_ty(RelationMode::Equate, lhs, rhs) {
                        Ok(promise) => {
                            promise.report_loud();
                        }
                        Err(_) => {
                            break 'try_prim;
                        }
                    }
                }
                EquateOrSet::Unrelated(rhs_set) => {
                    if prim_fork.unify_ty_and_simple_set(lhs, rhs_set).is_err() {
                        break 'try_prim;
                    }
                }
            }

            *self.ccx_mut() = prim_fork;

            let unit_ty = TyKind::Tuple(ListIntern::new_empty(s)).intern(s);

            // TODO
            return self.put_thir_expr(expr, unit_ty, move |bcx| {
                let s = bcx.session();

                bcx.create_primitive_assign_op(
                    expr.r(s).span,
                    kind_info.pair_op,
                    lhs,
                    lhs_expr,
                    rhs_expr,
                )
            });
        }

        // Otherwise, attempt to perform an overloaded operation.
        let result_ty = self.ccx_mut().fresh_ty_infer(
            HrtbUniverse::ROOT,
            InferTyVarSourceInfo::OverloadedResult {
                span: expr.r(s).span,
            },
        );

        let op_trait_spec = TraitSpec {
            def: kind_info.overload.unwrap(),
            params: [
                TraitParam::Equals(TyOrRe::Ty(rhs)),
                TraitParam::Equals(TyOrRe::Ty(result_ty)),
            ]
            .intern_iter(s),
        };

        self.ccx_mut()
            .oblige_ty_meets_trait_instantiated(
                ClauseFuel::fresh(),
                HrtbUniverse::ROOT,
                lhs,
                op_trait_spec,
            )
            // TODO
            .map({
                let span = expr.r(s).span;

                move |_ccx, error| SpannedError(span, error)
            })
            .report_loud();

        let ty = TyKind::Tuple(ListIntern::new_empty(s)).intern(s);

        self.put_thir_expr(expr, ty, move |bcx| {
            let s = bcx.session();
            let builder = bcx.thir_builder();

            let args = [
                bcx.confirm_thir_expr_post(lhs_expr),
                bcx.confirm_thir_expr_post(rhs_expr),
            ];

            bcx.create_thir_instance_call(
                expr.r(s).span,
                FnInstanceInner {
                    owner: FnOwner::Trait {
                        instance: op_trait_spec,
                        self_ty: lhs,
                        method: op_trait_spec
                            .def
                            .method_at_idx(s, FnIdMethodIdx::from_usize(0)),
                    },
                    early_args: None,
                }
                .intern(s),
                args.alloc_ptr_objs(builder),
            )
        })
    }

    fn create_primitive_assign_op(
        &mut self,
        span: Span,
        op: AstBinOpKind,
        lhs_ty: Ty,
        lhs_expr: Obj<HirExpr>,
        rhs_expr: Obj<HirExpr>,
    ) -> ThirExprKind {
        let s = self.session();
        let builder = self.thir_builder();

        let unit_ty = TyKind::Tuple(ListIntern::new_empty(s)).intern::<Ty>(s);
        let lhs_ref_ty = TyKind::Reference(Re::ERASED, Mutability::Mut, lhs_ty).intern::<Ty>(s);

        let lhs_stash = ThirLocal {
            mutability: Mutability::Not,
            name: LocalNameIdent::User(Ident::new(span, symbol!("lhs_stash"))),
            ty: self.ccx_mut().export(span, lhs_ref_ty),
        }
        .alloc_obj(builder);

        ThirExprKind::Block(
            ThirBlock {
                span,
                stmts: [
                    ThirStmt::Let(
                        ThirLetStmt {
                            span,
                            pat: self.create_thir_local_pat(span, lhs_stash),
                            init: Some(
                                ThirExpr {
                                    span,
                                    ty: self.ccx_mut().export(span, lhs_ref_ty),
                                    kind: LateInit::new(ThirExprKind::AddrOf(
                                        Mutability::Mut,
                                        self.confirm_thir_expr_post(lhs_expr),
                                    )),
                                }
                                .alloc_obj(builder),
                            ),
                            else_clause: None,
                        }
                        .alloc_obj(builder),
                    ),
                    ThirStmt::Expr(
                        ThirExpr {
                            span,
                            ty: self.ccx_mut().export(span, unit_ty),
                            kind: LateInit::new(ThirExprKind::Assign(
                                self.create_thir_local_deref_expr(span, lhs_stash),
                                ThirExpr {
                                    span,
                                    ty: self.ccx_mut().export(span, lhs_ty),
                                    kind: LateInit::new(ThirExprKind::PrimitiveBinOp(
                                        op,
                                        self.create_thir_local_deref_expr(span, lhs_stash),
                                        self.confirm_thir_expr_post(rhs_expr),
                                    )),
                                }
                                .alloc_obj(builder),
                            )),
                        }
                        .alloc_obj(builder),
                    ),
                ]
                .into(),
                last_expr: ThirBlockTrailing::Present(self.create_thir_unit_ctor(span)),
            }
            .alloc_obj(builder),
        )
    }

    pub fn check_expr_inner_index(
        &mut self,
        expr: Obj<HirExpr>,
        target: Obj<HirExpr>,
        index: Obj<HirExpr>,
        divergence: &mut Divergence,
    ) -> ThirExprConfirmedWithTy {
        let s = self.session();
        let lang_items = self.lang_items();

        let target_ty = self.check_expr(target, None).and_do(divergence);
        let index_ty = self.ccx_mut().fresh_ty_infer(
            HrtbUniverse::ROOT,
            InferTyVarSourceInfo::IndexInput {
                span: index.r(s).span,
            },
        );
        let output_ty = self.ccx_mut().fresh_ty_infer(
            HrtbUniverse::ROOT,
            InferTyVarSourceInfo::IndexOutput {
                span: expr.r(s).span,
            },
        );

        let index_trait = lang_items.index_trait().unwrap();

        let index_trait_spec = TraitSpec {
            def: index_trait,
            params: [
                TraitParam::Equals(TyOrRe::Ty(index_ty)),
                TraitParam::Equals(TyOrRe::Ty(output_ty)),
            ]
            .intern_iter(s),
        };

        self.ccx_mut()
            .oblige_ty_meets_trait_instantiated(
                ClauseFuel::fresh(),
                HrtbUniverse::ROOT,
                target_ty,
                index_trait_spec,
            )
            // TODO
            .map({
                let span = expr.r(s).span;
                move |_ccx, error| SpannedError(span, error)
            })
            .report_loud();

        self.check_expr_demand(index, index_ty).and_do(divergence);

        self.put_thir_expr(expr, output_ty, move |bcx| {
            let s = bcx.session();
            let builder = bcx.thir_builder();

            let args = [
                bcx.confirm_thir_expr_post(target),
                bcx.confirm_thir_expr_post(index),
            ];

            bcx.create_thir_instance_call(
                expr.r(s).span,
                FnInstanceInner {
                    owner: FnOwner::Trait {
                        instance: index_trait_spec,
                        self_ty: target_ty,
                        method: index_trait_spec
                            .def
                            .method_at_idx(s, FnIdMethodIdx::from_usize(0)),
                    },
                    early_args: None,
                }
                .intern(s),
                args.alloc_ptr_objs(builder),
            )
        })
    }
}

// === Helpers === //

#[derive(Debug, Copy, Clone)]
pub struct UnaryOperation {
    pub lhs: SimpleTySet,
    pub overload: Option<TraitId>,
}

#[derive(Debug, Copy, Clone)]
pub struct BinaryOperation {
    pub lhs: SimpleTySet,
    pub rhs: EquateOrSet,
    pub out: EquateOrTy,
    pub overload: Option<TraitId>,
}

#[derive(Debug, Copy, Clone)]
pub struct AssignOperation {
    pub lhs: SimpleTySet,
    pub rhs: EquateOrSet,
    pub pair_op: AstBinOpKind,
    pub overload: Option<TraitId>,
}

#[derive(Debug, Copy, Clone)]
pub enum EquateOrSet {
    EqualsLhs,
    Unrelated(SimpleTySet),
}

#[derive(Debug, Copy, Clone)]
pub enum EquateOrTy {
    EqualsLhs,
    Unrelated(Ty),
}

pub fn peel_ref_for_prim_op(ccx: &mut ClauseCx<'_>, ty: Ty) -> Ty {
    let s = ccx.session();

    let ty = ccx.peel_ty_infer_var_after_poll(ty);

    match *ty.r(s) {
        TyKind::Reference(_re, _muta, pointee) => pointee,
        _ => ty,
    }
}

// Inspired by `enforce_builtin_binop_types` in `rustc`.
impl BodyCtxt<'_, '_> {
    pub fn decode_un_op_kind(&self, op: AstUnOpKind) -> UnaryOperation {
        let lang_items = self.lang_items();

        match op {
            AstUnOpKind::Deref => UnaryOperation {
                lhs: SimpleTySet::empty(),
                overload: lang_items.deref_trait(),
            },
            AstUnOpKind::Not => UnaryOperation {
                lhs: SimpleTySet::INT | SimpleTySet::BOOL,
                overload: lang_items.not_trait(),
            },
            AstUnOpKind::Neg => UnaryOperation {
                lhs: SimpleTySet::SIGNED_NUM,
                overload: lang_items.neg_trait(),
            },
        }
    }

    pub fn decode_bin_op_kind(&self, op: AstBinOpKind) -> BinaryOperation {
        let s = self.session();
        let lang_items = self.lang_items();

        match op {
            AstBinOpKind::Add => BinaryOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.add_trait(),
            },
            AstBinOpKind::Sub => BinaryOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.sub_trait(),
            },
            AstBinOpKind::Mul => BinaryOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.mul_trait(),
            },
            AstBinOpKind::Div => BinaryOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.div_trait(),
            },
            AstBinOpKind::Rem => BinaryOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.rem_trait(),
            },
            AstBinOpKind::And | AstBinOpKind::Or => BinaryOperation {
                lhs: SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: None,
            },
            AstBinOpKind::BitXor => BinaryOperation {
                lhs: SimpleTySet::INT | SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.bit_xor_trait(),
            },
            AstBinOpKind::BitAnd => BinaryOperation {
                lhs: SimpleTySet::INT | SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.bit_and_trait(),
            },
            AstBinOpKind::BitOr => BinaryOperation {
                lhs: SimpleTySet::INT | SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.bit_or_trait(),
            },
            AstBinOpKind::Shl => BinaryOperation {
                lhs: SimpleTySet::INT,
                rhs: EquateOrSet::Unrelated(SimpleTySet::INT),
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.bit_shl_trait(),
            },
            AstBinOpKind::Shr => BinaryOperation {
                lhs: SimpleTySet::INT,
                rhs: EquateOrSet::Unrelated(SimpleTySet::INT),
                out: EquateOrTy::EqualsLhs,
                overload: lang_items.bit_shr_trait(),
            },
            AstBinOpKind::Eq => BinaryOperation {
                lhs: SimpleTySet::NUM | SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::Unrelated(TyKind::Simple(SimpleTyKind::Bool).intern(s)),
                overload: lang_items.partial_eq_trait(),
            },
            AstBinOpKind::Lt
            | AstBinOpKind::Le
            | AstBinOpKind::Ne
            | AstBinOpKind::Ge
            | AstBinOpKind::Gt => BinaryOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                out: EquateOrTy::Unrelated(TyKind::Simple(SimpleTyKind::Bool).intern(s)),
                overload: lang_items.ord_trait(),
            },
        }
    }

    pub fn decode_assign_op_kind(&self, op: AstAssignOpKind) -> AssignOperation {
        let lang_items = self.lang_items();

        match op {
            AstAssignOpKind::Add => AssignOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::Add,
                overload: lang_items.add_assign_trait(),
            },
            AstAssignOpKind::Sub => AssignOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::Sub,
                overload: lang_items.sub_assign_trait(),
            },
            AstAssignOpKind::Mul => AssignOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::Mul,
                overload: lang_items.mul_assign_trait(),
            },
            AstAssignOpKind::Div => AssignOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::Div,
                overload: lang_items.div_assign_trait(),
            },
            AstAssignOpKind::Rem => AssignOperation {
                lhs: SimpleTySet::NUM,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::Rem,
                overload: lang_items.rem_assign_trait(),
            },
            AstAssignOpKind::BitXor => AssignOperation {
                lhs: SimpleTySet::INT | SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::BitXor,
                overload: lang_items.bit_xor_assign_trait(),
            },
            AstAssignOpKind::BitAnd => AssignOperation {
                lhs: SimpleTySet::INT | SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::BitAnd,
                overload: lang_items.bit_and_assign_trait(),
            },
            AstAssignOpKind::BitOr => AssignOperation {
                lhs: SimpleTySet::INT | SimpleTySet::BOOL,
                rhs: EquateOrSet::EqualsLhs,
                pair_op: AstBinOpKind::BitOr,
                overload: lang_items.bit_or_assign_trait(),
            },
            AstAssignOpKind::Shl => AssignOperation {
                lhs: SimpleTySet::INT,
                rhs: EquateOrSet::Unrelated(SimpleTySet::INT),
                pair_op: AstBinOpKind::Shl,
                overload: lang_items.bit_shl_assign_trait(),
            },
            AstAssignOpKind::Shr => AssignOperation {
                lhs: SimpleTySet::INT,
                rhs: EquateOrSet::Unrelated(SimpleTySet::INT),
                pair_op: AstBinOpKind::Shl,
                overload: lang_items.bit_shr_assign_trait(),
            },
        }
    }
}
