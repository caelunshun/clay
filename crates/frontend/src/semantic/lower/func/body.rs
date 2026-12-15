use crate::{
    base::{Diag, ErrorGuaranteed, HasSpan as _, LeafDiag, Span},
    parse::{
        ast::{
            AstBinOpKind, AstBinOpSpanned, AstBlock, AstExpr, AstExprKind, AstMatchArm,
            AstPatStructRest, AstRangeExpr, AstRangeLimits, AstStmt, AstStmtKind, AstStmtLet,
            AstStructRest, AstUnOpKind,
        },
        token::Lifetime,
    },
    semantic::{
        lower::{
            entry::IntraItemLowerCtxt,
            func::{pat::PatOrRest, path::PathResolvedValue},
        },
        syntax::{
            HirBlock, HirExpr, HirExprKind, HirLabelledBlock, HirLetStmt, HirMatchArm, HirPat,
            HirPatKind, HirPatListFrontAndTail, HirPatNamedField, HirRangeExpr, HirStmt,
            HirStructExpr, HirStructNamedField, LabelTargetKind, LocalNameSymbol, SigGenericList,
        },
    },
    utils::salsa::ListIntern,
};
use balsa::{LateInit, Obj, ObjIterExt, ObjPointee as _, ObjPtrIterExt, ObjPtrList};
use salsa::SalsaValue;
use std::{fmt, mem};

// === Body lowering === //

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn lookup_label(
        &mut self,
        expr_span: Span<'db>,
        label: Option<Lifetime<'db>>,
    ) -> Result<HirLabelledBlock<'db>, ErrorGuaranteed> {
        let s = self.session;

        let Some(label) = label else {
            return match self.innermost_block {
                Some(block) => Ok(block),
                None => Err(Diag::span_err(expr_span, "no parent block").emit()),
            };
        };

        let resolved = self.block_label_names.lookup(label.name);

        let Some(&resolved) = resolved else {
            return Err(Diag::span_err(label.span(s), "block label not found").emit());
        };

        Ok(resolved)
    }

    pub fn lower_block_with_label(
        &mut self,
        owner: HirLabelledBlock<'db>,
        label: Option<Lifetime<'db>>,
        block: &AstBlock<'db>,
    ) -> Obj<'db, HirBlock<'db>> {
        self.scoped(|this| {
            if let Some(label) = label {
                this.block_label_names.define(label.name, owner);
            }

            let prev_block = {
                let value = this.innermost_block;

                mem::replace(
                    &mut this.innermost_block,
                    if owner.kind.implicit_innermost() {
                        Some(owner)
                    } else {
                        value
                    },
                )
            };

            let res = this.lower_block_inner(block);

            this.innermost_block = prev_block;

            res
        })
    }

    pub fn lower_opt_block(
        &mut self,
        block: Option<&AstBlock<'db>>,
    ) -> Option<Obj<'db, HirBlock<'db>>> {
        block.map(|block| self.lower_block(block))
    }

    pub fn lower_block(&mut self, block: &AstBlock<'db>) -> Obj<'db, HirBlock<'db>> {
        self.scoped(|this| this.lower_block_inner(block))
    }

    fn lower_block_inner(&mut self, block: &AstBlock<'db>) -> Obj<'db, HirBlock<'db>> {
        let builder = self.hir_builder;

        let stmts = block
            .stmts
            .iter()
            .flat_map(|stmt| self.lower_stmt(stmt))
            .collect::<Vec<_>>();

        let last_expr = self.lower_opt_expr(block.last_expr.as_ref());

        HirBlock {
            span: block.span,
            stmts,
            last_expr,
        }
        .alloc_obj(builder)
    }

    pub fn lower_block_as_expr(&mut self, block: &AstBlock<'db>) -> Obj<'db, HirExpr<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        let block = self.lower_block(block);

        HirExpr {
            span: block.r(s).span,
            kind: LateInit::new(HirExprKind::Block(block)),
        }
        .alloc_obj(builder)
    }

    pub fn lower_stmt(&mut self, stmt: &AstStmt<'db>) -> Option<HirStmt<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        match &stmt.kind {
            AstStmtKind::Expr(expr) => Some(HirStmt::Expr(self.lower_expr(expr))),
            AstStmtKind::Let(AstStmtLet {
                pat,
                ascription,
                init,
                else_clause,
            }) => {
                let init = self.lower_opt_expr(init.as_deref());
                let else_clause = self.lower_opt_block(else_clause.as_deref());
                let pat = self.lower_pat(pat);

                Some(HirStmt::Let(
                    HirLetStmt {
                        span: stmt.span,
                        pat,
                        ascription: self.lower_opt_ty(ascription.as_deref()),
                        init,
                        else_clause,
                    }
                    .alloc_obj(builder),
                ))
            }
            AstStmtKind::Item(..) => {
                // (already lowered elsewhere)
                None
            }
        }
    }

    pub fn lower_exprs(&mut self, exprs: &[AstExpr<'db>]) -> ObjPtrList<'db, HirExpr<'db>> {
        let builder = self.hir_builder;

        exprs
            .iter()
            .map(|expr| self.lower_expr(expr))
            .alloc_ptr_objs(builder)
    }

    pub fn lower_opt_expr(
        &mut self,
        expr: Option<&AstExpr<'db>>,
    ) -> Option<Obj<'db, HirExpr<'db>>> {
        expr.map(|v| self.lower_expr(v))
    }

    pub fn lower_opt_expr_or_unit(
        &mut self,
        parent_span: Span<'db>,
        expr: Option<&AstExpr<'db>>,
    ) -> Obj<'db, HirExpr<'db>> {
        let builder = self.hir_builder;

        match expr {
            Some(expr) => self.lower_expr(expr),
            None => HirExpr {
                span: parent_span,
                kind: LateInit::new(HirExprKind::Tuple(ObjPtrList::new_iter(builder, []))),
            }
            .alloc_obj(builder),
        }
    }

    pub fn lower_expr(&mut self, ast: &AstExpr<'db>) -> Obj<'db, HirExpr<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        let expr = HirExpr {
            span: ast.span,
            kind: LateInit::uninit(),
        }
        .alloc_obj(builder);

        let kind = match &ast.kind {
            AstExprKind::Array(exprs) => HirExprKind::Array(self.lower_exprs(exprs)),
            AstExprKind::Call(callee, args) => {
                if let AstExprKind::Field(receiver, method) = &callee.kind {
                    HirExprKind::MethodCall {
                        receiver: self.lower_expr(receiver),
                        name: *method,
                        generics: None,
                        args: self.lower_exprs(args),
                    }
                } else {
                    HirExprKind::Call(self.lower_expr(callee), self.lower_exprs(args))
                }
            }
            AstExprKind::Paren(expr) => {
                return self.lower_expr(expr);
            }
            AstExprKind::Tuple(exprs) => HirExprKind::Tuple(self.lower_exprs(exprs)),
            AstExprKind::Binary(op, lhs, rhs) => {
                HirExprKind::Binary(*op, self.lower_expr(lhs), self.lower_expr(rhs))
            }
            AstExprKind::Unary(op, expr) => HirExprKind::Unary(*op, self.lower_expr(expr)),
            AstExprKind::Lit(lit) => HirExprKind::Literal(*lit),
            AstExprKind::Cast(expr, as_ty) => {
                HirExprKind::Cast(self.lower_expr(expr), self.lower_ty(as_ty))
            }
            AstExprKind::Use(expr) => HirExprKind::Use(self.lower_expr(expr)),
            AstExprKind::Let(..) => HirExprKind::Error(
                Diag::span_err(
                    ast.span,
                    "`let` only allowed in statements or if-`let` chains",
                )
                .emit(),
            ),
            AstExprKind::If {
                cond,
                truthy,
                falsy,
            } => self.scoped(|this| HirExprKind::If {
                cond: this.lower_let_chain(cond),
                truthy: this.lower_block_as_expr(truthy),
                falsy: this.lower_opt_expr(falsy.as_deref()),
            }),
            AstExprKind::While { cond, block, label } => self.scoped(|this| {
                HirExprKind::While(
                    this.lower_let_chain(cond),
                    this.lower_block_with_label(
                        HirLabelledBlock {
                            target: expr,
                            kind: LabelTargetKind::While,
                        },
                        *label,
                        block,
                    ),
                )
            }),
            AstExprKind::ForLoop {
                pat,
                iter,
                body,
                label,
            } => {
                let iter = self.lower_expr(iter);
                let pat = self.lower_pat(pat);
                let body = self.lower_block_with_label(
                    HirLabelledBlock {
                        target: expr,
                        kind: LabelTargetKind::For,
                    },
                    *label,
                    body,
                );

                HirExprKind::ForLoop { pat, iter, body }
            }
            AstExprKind::Loop(block, label) => HirExprKind::Loop(self.lower_block_with_label(
                HirLabelledBlock {
                    target: expr,
                    kind: LabelTargetKind::Loop,
                },
                *label,
                block,
            )),
            AstExprKind::Match(scrutinee, arms) => HirExprKind::Match(
                self.lower_expr(scrutinee),
                arms.iter()
                    .map(|arm| self.lower_match_arm(arm))
                    .alloc_ptr_objs(builder),
            ),
            AstExprKind::Block(block, label) => HirExprKind::Block(self.lower_block_with_label(
                HirLabelledBlock {
                    target: expr,
                    kind: LabelTargetKind::Block,
                },
                *label,
                block,
            )),
            AstExprKind::Assign(lhs, rhs) => {
                HirExprKind::Assign(self.lower_lvalue(lhs), self.lower_expr(rhs))
            }
            AstExprKind::AssignOp(op, lhs, rhs) => {
                HirExprKind::AssignOp(*op, self.lower_expr(lhs), self.lower_expr(rhs))
            }
            AstExprKind::Field(expr, name) => HirExprKind::Field(self.lower_expr(expr), *name),
            AstExprKind::GenericMethodCall {
                target,
                method,
                generics,
                args,
            } => {
                let (positional, associated) = self.lower_generic_params_syntactic(&generics.list);

                if let Some(associated) = associated.first() {
                    Diag::span_err(
                        associated.span,
                        "method does not have associated type constraints",
                    )
                    .emit();
                }

                HirExprKind::MethodCall {
                    receiver: self.lower_expr(target),
                    name: *method,
                    generics: Some(SigGenericList {
                        segment_span: generics.span.to_hashable(),
                        elems: ListIntern::new_slice(s, &positional),
                    }),
                    args: self.lower_exprs(args),
                }
            }
            AstExprKind::Index(expr, index) => {
                HirExprKind::Index(self.lower_expr(expr), self.lower_expr(index))
            }
            AstExprKind::Range(inner) => HirExprKind::Range(self.lower_range_expr(ast.span, inner)),
            AstExprKind::Underscore => HirExprKind::Error(
                Diag::span_err(
                    ast.span,
                    "in expressions, `_` can only be used on the left-hand side of an assignment",
                )
                .emit(),
            ),
            AstExprKind::Path(path) => 'path: {
                let res = match self.resolve_expr_path(path).fail_on_unbound_local(s) {
                    Ok(v) => v,
                    Err(err) => {
                        break 'path HirExprKind::Error(err);
                    }
                };

                let Some(res_val) = res.as_value(s, path) else {
                    break 'path HirExprKind::Error(
                        Diag::span_err(
                            path.span,
                            format_args!("expected value, got {}", res.bare_what(s)),
                        )
                        .emit(),
                    );
                };

                match res_val {
                    PathResolvedValue::Local(local) => HirExprKind::Local(local),
                    PathResolvedValue::FnItem(def, params) => HirExprKind::FnItemLit(def, params),
                    PathResolvedValue::TypeRelative {
                        self_ty,
                        as_trait,
                        assoc,
                    } => HirExprKind::TypeRelative {
                        self_ty,
                        as_trait,
                        assoc_name: assoc.name,
                        assoc_args: assoc.args,
                    },
                    PathResolvedValue::AdtCtorTy(ty) => HirExprKind::AdtCtorTy(ty),
                    PathResolvedValue::AdtCtorEnumVariant(def, params) => {
                        HirExprKind::AdtCtorEnumVariant(def, params)
                    }
                }
            }
            AstExprKind::AddrOf(muta, expr) => {
                HirExprKind::AddrOf(muta.as_muta(), self.lower_expr(expr))
            }
            AstExprKind::Break(label, value) => match self.lookup_label(ast.span, *label) {
                Ok(label) => 'lower: {
                    if let Some(value) = &value
                        && !label.kind.can_break_with_value()
                    {
                        let err = Diag::span_err(
                            value.span,
                            format_args!(
                                "cannot `break` with a value from {}",
                                label.kind.a_what(s)
                            ),
                        )
                        .child(LeafDiag::span_note(
                            label.target.r(s).span,
                            format_args!("{} the `break` points to", label.kind.what(s)),
                        ))
                        .emit();

                        break 'lower HirExprKind::Error(err);
                    }

                    HirExprKind::Break {
                        label,
                        value: label.kind.can_break_with_value().then(|| {
                            self.lower_opt_expr_or_unit(
                                ast.span,
                                value
                                    .as_deref()
                                    .filter(|_| label.kind.can_break_with_value()),
                            )
                        }),
                    }
                }
                Err(err) => HirExprKind::Error(err),
            },
            AstExprKind::Continue(label) => 'lower: {
                let label = match self.lookup_label(ast.span, *label) {
                    Ok(v) => v,
                    Err(err) => break 'lower HirExprKind::Error(err),
                };

                if !label.kind.can_continue() {
                    let err = Diag::span_err(
                        ast.span,
                        format_args!("cannot `continue` inside {}", label.kind.a_what(s)),
                    )
                    .child(LeafDiag::span_note(
                        label.target.r(s).span,
                        format_args!("{} the `continue` points to", label.kind.what(s)),
                    ))
                    .emit();

                    break 'lower HirExprKind::Error(err);
                }

                HirExprKind::Continue(label)
            }
            AstExprKind::Return(expr) => {
                HirExprKind::Return(self.lower_opt_expr_or_unit(ast.span, expr.as_deref()))
            }
            AstExprKind::Struct(path, fields, rest) => 'path: {
                let res = match self.resolve_expr_path(path).fail_on_unbound_local(s) {
                    Ok(v) => v,
                    Err(err) => break 'path HirExprKind::Error(err),
                };

                let Some(ctor) = res.as_adt(s, path) else {
                    break 'path HirExprKind::Error(
                        Diag::span_err(
                            path.span,
                            format_args!(
                                "expected named struct or enum variant, got {}",
                                res.bare_what(s),
                            ),
                        )
                        .emit(),
                    );
                };

                let fields = fields
                    .iter()
                    .map(|field| {
                        let initializer = match &field.expr {
                            Some(expr) => self.lower_expr(expr),
                            None => {
                                let kind = if let Some(def) = self
                                    .func_local_names
                                    .lookup(LocalNameSymbol::User(field.name.text))
                                {
                                    HirExprKind::Local(*def)
                                } else {
                                    HirExprKind::Error(
                                        Diag::span_err(
                                            field.name.span,
                                            format_args!(
                                                "`{}` not found in scope",
                                                field.name.text
                                            ),
                                        )
                                        .emit(),
                                    )
                                };

                                HirExpr {
                                    span: field.name.span,
                                    kind: LateInit::new(kind),
                                }
                                .alloc_obj(builder)
                            }
                        };

                        HirStructNamedField {
                            name: field.name,
                            init: initializer,
                        }
                    })
                    .alloc_objs(builder);

                let rest = match rest {
                    AstStructRest::Base(expr) => Some(self.lower_expr(expr)),
                    AstStructRest::Rest(span) => {
                        Diag::span_err(span.shrink_to_hi(s), "base expression required after `..`")
                            .emit();

                        None
                    }
                    AstStructRest::None => None,
                };

                HirExprKind::Struct(HirStructExpr {
                    ctor_span: path.span,
                    ctor,
                    fields,
                    rest,
                })
            }
            AstExprKind::Error(err) => HirExprKind::Error(*err),
        };

        LateInit::init(s, &expr.r(s).kind, kind);

        expr
    }

    pub fn lower_range_expr(
        &mut self,
        span: Span<'db>,
        ast: &AstRangeExpr<'db>,
    ) -> HirRangeExpr<'db> {
        let mut limits = ast.limits;

        if ast.low.is_none() && ast.high.is_none() && ast.limits == AstRangeLimits::Closed {
            Diag::span_err(span, "inclusive range with no end").emit();
            limits = AstRangeLimits::HalfOpen;
        }

        HirRangeExpr {
            low: self.lower_opt_expr(ast.low.as_deref()),
            high: self.lower_opt_expr(ast.high.as_deref()),
            limits,
        }
    }

    pub fn lower_let_chain(&mut self, expr: &AstExpr<'db>) -> Obj<'db, HirExpr<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        #[derive(Debug, Copy, Clone, SalsaValue)]
        enum BrokenOutViolation<'db> {
            NotYetReported(AstBinOpSpanned<'db>),
            AlreadyReported(ErrorGuaranteed),
        }

        let mut broken_out_violation = None;

        let parts = self
            .flatten_right_associative_bin_op_chain(expr, |_| true)
            .into_iter()
            .map(|(prev_op, expr)| {
                if let Some(prev_op) = prev_op
                    && prev_op.kind != AstBinOpKind::And
                {
                    broken_out_violation = Some(BrokenOutViolation::NotYetReported(prev_op));
                }

                let expr = if let Some(broken_out_violation) = &mut broken_out_violation {
                    match &expr.kind {
                        AstExprKind::Let(_pat, _scrutinee, _eq_span) => {
                            let err = match *broken_out_violation {
                                BrokenOutViolation::NotYetReported(culprit_op) => Diag::span_err(
                                    culprit_op.span,
                                    format_args!(
                                        "{} not allowed in if-`let` chain",
                                        culprit_op.kind.punct().expectation_name(),
                                    ),
                                )
                                .secondary(
                                    expr.span,
                                    format_args!(
                                        "`let` expression used here after the {}",
                                        culprit_op.kind.punct().expectation_name(),
                                    ),
                                )
                                .emit(),

                                // Leech off the previous error.
                                BrokenOutViolation::AlreadyReported(err) => err,
                            };

                            *broken_out_violation = BrokenOutViolation::AlreadyReported(err);

                            HirExpr {
                                span: expr.span,
                                kind: LateInit::new(HirExprKind::Error(err)),
                            }
                            .alloc_obj(builder)
                        }
                        _ => self.lower_expr(expr),
                    }
                } else {
                    match &expr.kind {
                        AstExprKind::Let(pat, scrutinee, _eq_span) => {
                            let scrutinee = self.lower_expr(scrutinee);
                            let pat = self.lower_pat(pat);

                            HirExpr {
                                span: expr.span,
                                kind: LateInit::new(HirExprKind::Let(pat, scrutinee)),
                            }
                            .alloc_obj(builder)
                        }
                        _ => self.lower_expr(expr),
                    }
                };

                (prev_op, expr)
            })
            .collect::<Vec<_>>();

        self.recombine_right_associative_bin_op_chain(parts)
    }

    pub fn lower_match_arm(&mut self, arm: &AstMatchArm<'db>) -> Obj<'db, HirMatchArm<'db>> {
        self.scoped(|this| {
            let builder = this.hir_builder;
            let pat = this.lower_pat(&arm.pat);
            let guard = arm.guard.as_ref().map(|guard| this.lower_let_chain(guard));
            let body = this.lower_expr(&arm.body);

            HirMatchArm {
                span: arm.span,
                pat,
                guard,
                body,
            }
            .alloc_obj(builder)
        })
    }

    pub fn lower_lvalue(&mut self, expr: &AstExpr<'db>) -> Obj<'db, HirPat<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        let kind = match &expr.kind {
            AstExprKind::Paren(expr) => {
                return self.lower_lvalue(expr);
            }

            AstExprKind::Array(elems) => {
                HirPatKind::Slice(self.lower_lvalue_list_front_and_tail("slice", elems))
            }
            AstExprKind::Tuple(elems) => {
                HirPatKind::Tuple(self.lower_lvalue_list_front_and_tail("tuple", elems))
            }
            AstExprKind::Underscore => HirPatKind::Hole,

            AstExprKind::Binary(
                AstBinOpSpanned {
                    span: _,
                    kind: AstBinOpKind::BitOr,
                },
                _lhs,
                _rhs,
            ) => HirPatKind::Or(
                self.flatten_right_associative_bin_op_chain(expr, |op| op == AstBinOpKind::BitOr)
                    .into_iter()
                    .map(|(_span, pat)| self.lower_lvalue(pat))
                    .alloc_ptr_objs(builder),
            ),
            AstExprKind::AddrOf(muta, pointee) => {
                HirPatKind::Deref(muta.as_muta(), self.lower_lvalue(pointee))
            }
            AstExprKind::Struct(path, fields, rest) => 'path: {
                let res = match self.resolve_expr_path(path).fail_on_unbound_local(s) {
                    Ok(v) => v,
                    Err(err) => break 'path HirPatKind::Error(err),
                };

                let Some(ctor) = res.as_adt(s, path) else {
                    break 'path HirPatKind::Error(
                        Diag::span_err(
                            path.span,
                            format_args!(
                                "expected named struct or enum variant, got {}",
                                res.bare_what(s)
                            ),
                        )
                        .emit(),
                    );
                };

                let fields = fields
                    .iter()
                    .map(|field| HirPatNamedField {
                        name: field.name,
                        pat: match &field.expr {
                            Some(pat) => self.lower_lvalue(pat),
                            None => {
                                let place = if let Some(def) = self
                                    .func_local_names
                                    .lookup(LocalNameSymbol::User(field.name.text))
                                {
                                    HirExprKind::Local(*def)
                                } else {
                                    HirExprKind::Error(
                                        Diag::span_err(
                                            field.name.span,
                                            format_args!(
                                                "`{}` not found in scope",
                                                field.name.text
                                            ),
                                        )
                                        .emit(),
                                    )
                                };

                                let place = HirExpr {
                                    span: field.name.span,
                                    kind: LateInit::new(place),
                                }
                                .alloc_obj(builder);

                                HirPat {
                                    span: field.name.span,
                                    kind: HirPatKind::PlaceExpr(place),
                                }
                                .alloc_obj(builder)
                            }
                        },
                    })
                    .alloc_objs(builder);

                let rest = match *rest {
                    AstStructRest::Base(ref rest_expr) => {
                        Diag::span_err(
                            rest_expr.span,
                            "functional record updates are not allowed in destructuring \
                             assignments",
                        )
                        .emit();

                        AstPatStructRest::Rest(rest_expr.span)
                    }
                    AstStructRest::Rest(span) => AstPatStructRest::Rest(span),
                    AstStructRest::None => AstPatStructRest::None,
                };

                HirPatKind::AdtNamed(ctor, fields, rest)
            }
            AstExprKind::Call(path, fields) if let AstExprKind::Path(path) = &path.kind => 'path: {
                let res = match self.resolve_expr_path(path).fail_on_unbound_local(s) {
                    Ok(v) => v,
                    Err(err) => break 'path HirPatKind::Error(err),
                };

                let Some(ctor) = res.as_adt(s, path) else {
                    break 'path HirPatKind::Error(
                        Diag::span_err(
                            path.span,
                            format_args!(
                                "expected named struct or enum variant, got {}",
                                res.bare_what(s)
                            ),
                        )
                        .emit(),
                    );
                };

                let fields =
                    self.lower_pat_list_front_and_tail_generic("tuple", fields, |this, ast| {
                        match &ast.kind {
                            AstExprKind::Range(AstRangeExpr {
                                low: None,
                                high: None,
                                limits: AstRangeLimits::HalfOpen,
                            }) => PatOrRest::Rest(ast.span),
                            _ => PatOrRest::Pat(this.lower_lvalue(ast)),
                        }
                    });

                HirPatKind::AdtTuple(ctor, fields)
            }

            AstExprKind::Block(..)
            | AstExprKind::Field(..)
            | AstExprKind::Index(..)
            | AstExprKind::Path(..)
            | AstExprKind::Unary(AstUnOpKind::Deref, ..) => {
                HirPatKind::PlaceExpr(self.lower_expr(expr))
            }

            AstExprKind::Cast(..)
            | AstExprKind::Use(..)
            | AstExprKind::Let(..)
            | AstExprKind::If { .. }
            | AstExprKind::While { .. }
            | AstExprKind::ForLoop { .. }
            | AstExprKind::Loop(..)
            | AstExprKind::Match(..)
            | AstExprKind::Assign(..)
            | AstExprKind::AssignOp(..)
            | AstExprKind::GenericMethodCall { .. }
            | AstExprKind::Break(..)
            | AstExprKind::Continue(..)
            | AstExprKind::Return(..)
            | AstExprKind::Unary(AstUnOpKind::Not, ..)
            | AstExprKind::Unary(AstUnOpKind::Neg, ..)
            | AstExprKind::Binary(
                AstBinOpSpanned {
                    kind:
                        AstBinOpKind::Add
                        | AstBinOpKind::Sub
                        | AstBinOpKind::Mul
                        | AstBinOpKind::Div
                        | AstBinOpKind::Rem
                        | AstBinOpKind::And
                        | AstBinOpKind::Or
                        | AstBinOpKind::BitXor
                        | AstBinOpKind::BitAnd
                        | AstBinOpKind::Shl
                        | AstBinOpKind::Shr
                        | AstBinOpKind::Eq
                        | AstBinOpKind::Lt
                        | AstBinOpKind::Le
                        | AstBinOpKind::Ne
                        | AstBinOpKind::Ge
                        | AstBinOpKind::Gt,
                    ..
                },
                ..,
            )
            | AstExprKind::Range(..)
            | AstExprKind::Lit(_)
            | AstExprKind::Call(_, _) => HirPatKind::Error(
                Diag::span_err(expr.span, "invalid left-hand side of assignment").emit(),
            ),

            AstExprKind::Error(err) => HirPatKind::Error(*err),
        };

        HirPat {
            span: expr.span,
            kind,
        }
        .alloc_obj(builder)
    }

    pub fn lower_lvalue_list<'a>(
        &mut self,
        exprs: impl IntoIterator<Item = &'a AstExpr<'db>, IntoIter: ExactSizeIterator>,
    ) -> ObjPtrList<'db, HirPat<'db>>
    where
        'db: 'a,
    {
        let builder = self.hir_builder;

        exprs
            .into_iter()
            .map(|expr| self.lower_lvalue(expr))
            .alloc_ptr_objs(builder)
    }

    pub fn lower_lvalue_list_front_and_tail<'a>(
        &mut self,
        kind_name: impl fmt::Display,
        exprs: impl IntoIterator<Item = &'a AstExpr<'db>>,
    ) -> HirPatListFrontAndTail<'db>
    where
        'db: 'a,
    {
        self.lower_pat_list_front_and_tail_generic(kind_name, exprs, |this, expr| match expr.kind {
            AstExprKind::Range(AstRangeExpr {
                low: None,
                high: None,
                limits: AstRangeLimits::HalfOpen,
            }) => PatOrRest::Rest(expr.span),
            _ => PatOrRest::Pat(this.lower_lvalue(expr)),
        })
    }
}

// === Utils === //

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn flatten_right_associative_bin_op_chain<'ast>(
        &mut self,
        expr: &'ast AstExpr<'db>,
        mut filter_op: impl FnMut(AstBinOpKind) -> bool,
    ) -> Vec<(Option<AstBinOpSpanned<'db>>, &'ast AstExpr<'db>)> {
        let mut accum = Vec::new();
        let mut finger = expr;

        loop {
            if let AstExprKind::Binary(op, lhs, rhs) = &finger.kind
                && filter_op(op.kind)
            {
                accum.push((Some(*op), &**rhs));
                finger = lhs;
            } else {
                accum.push((None, finger));
                break;
            }
        }

        accum.reverse();

        accum
    }

    pub fn recombine_right_associative_bin_op_chain(
        &mut self,
        parts: impl IntoIterator<Item = (Option<AstBinOpSpanned<'db>>, Obj<'db, HirExpr<'db>>)>,
    ) -> Obj<'db, HirExpr<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        let mut parts = parts.into_iter();
        let (outer_op, mut outer) = parts.next().unwrap();
        debug_assert!(outer_op.is_none());

        for (op, part) in parts {
            outer = HirExpr {
                span: outer.r(s).span,
                kind: LateInit::new(HirExprKind::Binary(op.unwrap(), outer, part)),
            }
            .alloc_obj(builder);
        }

        outer
    }
}
