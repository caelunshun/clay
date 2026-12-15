use crate::{
    base::{Diag, ErrorGuaranteed, HasSpan as _, Span},
    parse::ast::AstUnOpKind,
    semantic::{
        analysis::typeck::driver::BodyCtxt,
        infer::FloatingInferVar,
        syntax::{
            FnInstance, HirExpr, HirLabelledBlock, HirLocal, HirPat, HirPatListFrontAndTail,
            InferTyVar, RelationMode, SigTyKind, ThirExpr, ThirExprKind, ThirLocal, ThirPat,
            ThirPatKind, ThirPatListFrontAndTail, Ty, TyKind,
        },
    },
    utils::{
        bump::RcBumpPtr,
        salsa::{ListIntern, ValueIntern as _, ValueInternExt as _},
    },
};
use balsa::{LateInit, Obj, ObjPointee, ObjPtrIterExt, ObjPtrList};
use bumpalo::Bump;
use clay_core::FastHashMap;
use derive_where::derive_where;
use salsa::SalsaValue;
use std::{cell::Cell, mem, rc::Rc};

// === Infrastructure === //

#[derive(Default)]
pub struct BodyCtxtConfirmState<'db, 'a, 'b> {
    arena: Rc<Bump>,
    started_confirmation: bool,
    expressions: ConfirmMap<'db, 'a, 'b, HirExpr<'db>, ThirExpr<'db>>,
    patterns: ConfirmMap<'db, 'a, 'b, HirPat<'db>, ThirPat<'db>>,
    locals: FastHashMap<Obj<'db, HirLocal<'db>>, Obj<'db, ThirLocal<'db>>>,
    fallback_infers: Vec<InferTyVar>,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct ThirExprResolution<'db> {
    pub pre_coerce: Obj<'db, ThirExpr<'db>>,
    pub post_coerce: Obj<'db, ThirExpr<'db>>,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct ThirPatResolution<'db> {
    #[expect(unused)]
    pub inner: Obj<'db, ThirPat<'db>>,
    pub outer: Obj<'db, ThirPat<'db>>,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct ThirExprConfirmedWithTy<'db> {
    pub expr: Obj<'db, HirExpr<'db>>,
    pub ty: Ty<'db>,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct ThirPatConfirmed<'db> {
    pub pat: Obj<'db, HirPat<'db>>,
}

/// Checking
impl<'db, 'a, 'b> BodyCtxt<'db, 'a, 'b> {
    pub fn put_thir_expr(
        &mut self,
        hir: Obj<'db, HirExpr<'db>>,
        ty: Ty<'db>,
        f: impl 'a + FnOnce(&mut Self) -> ThirExprKind<'db>,
    ) -> ThirExprConfirmedWithTy<'db> {
        assert!(!self.confirm_state.started_confirmation);

        self.confirm_state
            .expressions
            .put(self.confirm_state.arena.clone(), hir, ty, f);

        ThirExprConfirmedWithTy { expr: hir, ty }
    }

    pub fn put_thir_expr_err(
        &mut self,
        hir: Obj<'db, HirExpr<'db>>,
        err: ErrorGuaranteed,
    ) -> ThirExprConfirmedWithTy<'db> {
        let s = self.session();

        self.put_thir_expr(hir, TyKind::Error(err).intern(s), move |_bcx| {
            ThirExprKind::Error(err)
        })
    }

    pub fn refine_thir_expr(
        &mut self,
        hir: Obj<'db, HirExpr<'db>>,
        ty: Ty<'db>,
        f: impl 'a + FnOnce(&mut Self, Obj<'db, ThirExpr<'db>>) -> ThirExprKind<'db>,
    ) {
        assert!(!self.confirm_state.started_confirmation);

        self.confirm_state
            .expressions
            .refine(self.confirm_state.arena.clone(), hir, ty, f);
    }

    pub fn put_thir_pat(
        &mut self,
        hir: Obj<'db, HirPat<'db>>,
        ty: Ty<'db>,
        f: impl 'a + FnOnce(&mut Self) -> ThirPatKind<'db>,
    ) -> ThirPatConfirmed<'db> {
        assert!(!self.confirm_state.started_confirmation);

        self.confirm_state
            .patterns
            .put(self.confirm_state.arena.clone(), hir, ty, f);

        ThirPatConfirmed { pat: hir }
    }

    pub fn put_thir_pat_err(
        &mut self,
        hir: Obj<'db, HirPat<'db>>,
        err: ErrorGuaranteed,
    ) -> ThirPatConfirmed<'db> {
        let s = self.session();

        self.put_thir_pat(hir, TyKind::Error(err).intern(s), move |_bcx| {
            ThirPatKind::Error(err)
        })
    }

    pub fn refine_thir_pat(
        &mut self,
        hir: Obj<'db, HirPat<'db>>,
        ty: Ty<'db>,
        f: impl 'a + FnOnce(&mut Self, Obj<'db, ThirPat<'db>>) -> ThirPatKind<'db>,
    ) {
        assert!(!self.confirm_state.started_confirmation);

        self.confirm_state
            .patterns
            .refine(self.confirm_state.arena.clone(), hir, ty, f);
    }

    pub fn register_infer_with_fallback(&mut self, var: InferTyVar) {
        self.confirm_state.fallback_infers.push(var);
    }
}

/// Confirmation
impl<'db> BodyCtxt<'db, '_, '_> {
    pub fn begin_confirmation(&mut self) {
        let s = self.session();

        assert!(!self.confirm_state.started_confirmation);
        self.confirm_state.started_confirmation = true;

        // Assign fallbacks to integer literal inference holes.
        self.ccx_mut().poll_obligations();

        for idx in 0..self.confirm_state.fallback_infers.len() {
            let var = self.confirm_state.fallback_infers[idx];

            let Err(FloatingInferVar { perm_set, .. }) =
                self.ccx().lookup_ty_infer_var_without_poll(var)
            else {
                continue;
            };

            let var_ty = TyKind::InferVar(var).intern(s);

            let Some(fallback) = perm_set.to_infer_fallback(s) else {
                continue;
            };

            self.ccx_mut()
                .unify_ty_and_ty(RelationMode::Equate, var_ty, fallback)
                .unwrap()
                .report_never();

            self.ccx_mut().poll_obligations();
        }
    }

    pub fn confirm_thir_expr(&mut self, hir: Obj<'db, HirExpr<'db>>) -> ThirExprResolution<'db> {
        let s = self.session();

        assert!(self.confirm_state.started_confirmation);

        let ConfirmResolution { start, end } = ConfirmMap::confirm(
            self,
            |bcx| &mut bcx.confirm_state.expressions,
            ConfirmOrder::BuildingOutwards,
            hir.r(s).span,
            hir,
        );

        ThirExprResolution {
            pre_coerce: start,
            post_coerce: end,
        }
    }

    pub fn confirm_thir_expr_post(
        &mut self,
        hir: Obj<'db, HirExpr<'db>>,
    ) -> Obj<'db, ThirExpr<'db>> {
        self.confirm_thir_expr(hir).post_coerce
    }

    pub fn confirm_thir_expr_list_post(
        &mut self,
        hir: ObjPtrList<'db, HirExpr<'db>>,
    ) -> ObjPtrList<'db, ThirExpr<'db>> {
        let s = self.session();

        self.confirm_thir_expr_iter_post(hir.r(s).iter().copied())
    }

    pub fn confirm_thir_expr_iter_post(
        &mut self,
        hir: impl IntoIterator<Item = Obj<'db, HirExpr<'db>>, IntoIter: ExactSizeIterator>,
    ) -> ObjPtrList<'db, ThirExpr<'db>> {
        let builder = self.thir_builder();

        hir.into_iter()
            .map(|hir| self.confirm_thir_expr_post(hir))
            .alloc_ptr_objs(builder)
    }

    pub fn confirm_thir_pat(&mut self, hir: Obj<'db, HirPat<'db>>) -> ThirPatResolution<'db> {
        let s = self.session();

        assert!(self.confirm_state.started_confirmation);

        let ConfirmResolution { start, end } = ConfirmMap::confirm(
            self,
            |bcx| &mut bcx.confirm_state.patterns,
            ConfirmOrder::BuildingInwards,
            hir.r(s).span,
            hir,
        );

        ThirPatResolution {
            inner: start,
            outer: end,
        }
    }

    pub fn confirm_opt_thir_expr_post(
        &mut self,
        hir: Option<Obj<'db, HirExpr<'db>>>,
    ) -> Option<Obj<'db, ThirExpr<'db>>> {
        hir.map(|expr| self.confirm_thir_expr_post(expr))
    }

    pub fn confirm_thir_pat_outer(&mut self, hir: Obj<'db, HirPat<'db>>) -> Obj<'db, ThirPat<'db>> {
        self.confirm_thir_pat(hir).outer
    }

    pub fn confirm_opt_thir_pat_outer(
        &mut self,
        hir: Option<Obj<'db, HirPat<'db>>>,
    ) -> Option<Obj<'db, ThirPat<'db>>> {
        hir.map(|pat| self.confirm_thir_pat_outer(pat))
    }

    pub fn confirm_thir_pat_list_outer(
        &mut self,
        hir: ObjPtrList<'db, HirPat<'db>>,
    ) -> ObjPtrList<'db, ThirPat<'db>> {
        let s = self.session();
        let builder = self.thir_builder();

        hir.r(s)
            .iter()
            .map(|&hir| self.confirm_thir_pat_outer(hir))
            .alloc_ptr_objs(builder)
    }

    pub fn confirm_thir_opt_pat_list_outer(
        &mut self,
        hir: Option<ObjPtrList<'db, HirPat<'db>>>,
    ) -> Option<ObjPtrList<'db, ThirPat<'db>>> {
        hir.map(|v| self.confirm_thir_pat_list_outer(v))
    }

    pub fn confirm_thir_pat_list_front_and_tail_outer(
        &mut self,
        hir: HirPatListFrontAndTail<'db>,
    ) -> ThirPatListFrontAndTail<'db> {
        ThirPatListFrontAndTail {
            front: self.confirm_thir_pat_list_outer(hir.front),
            tail: self.confirm_thir_opt_pat_list_outer(hir.tail),
        }
    }

    pub fn confirm_thir_local(&mut self, hir: Obj<'db, HirLocal<'db>>) -> Obj<'db, ThirLocal<'db>> {
        let s = self.session();
        let builder = self.thir_builder();

        let ty = self.type_of_local(hir);

        *self.confirm_state.locals.entry(hir).or_insert_with(|| {
            let hir = hir.r(s);

            ThirLocal {
                mutability: hir.mutability,
                name: hir.name,
                ty: self.ccx.export(hir.name.span(s), ty),
            }
            .alloc_obj(builder)
        })
    }
}

// === Synthesis === //

impl<'db> BodyCtxt<'db, '_, '_> {
    pub fn confirm_thir_label(&mut self, hir: HirLabelledBlock<'db>) -> Obj<'db, ThirExpr<'db>> {
        let HirLabelledBlock { target, kind: _ } = hir;

        self.confirm_thir_expr(target).pre_coerce
    }

    pub fn create_thir_local_expr(
        &mut self,
        span: Span<'db>,
        local: Obj<'db, ThirLocal<'db>>,
    ) -> Obj<'db, ThirExpr<'db>> {
        let s = self.session();
        let builder = self.thir_builder();

        ThirExpr {
            span,
            ty: local.r(s).ty,
            kind: LateInit::new(ThirExprKind::Local(local)),
        }
        .alloc_obj(builder)
    }

    pub fn create_thir_local_pat(
        &mut self,
        span: Span<'db>,
        local: Obj<'db, ThirLocal<'db>>,
    ) -> Obj<'db, ThirPat<'db>> {
        let s = self.session();
        let builder = self.thir_builder();

        ThirPat {
            span,
            ty: local.r(s).ty,
            kind: LateInit::new(ThirPatKind::Binding {
                by_ref: None,
                local,
                and_bind: None,
            }),
        }
        .alloc_obj(builder)
    }

    pub fn create_thir_local_deref_expr(
        &mut self,
        span: Span<'db>,
        local: Obj<'db, ThirLocal<'db>>,
    ) -> Obj<'db, ThirExpr<'db>> {
        let s = self.session();
        let builder = self.thir_builder();

        let SigTyKind::Reference(_re, _muta, pointee) = local.r(s).ty.r(s).kind else {
            unreachable!()
        };

        ThirExpr {
            span,
            ty: pointee,
            kind: LateInit::new(ThirExprKind::PrimitiveUnOp(
                AstUnOpKind::Deref,
                self.create_thir_local_expr(span, local),
            )),
        }
        .alloc_obj(builder)
    }

    pub fn create_thir_instance_call(
        &mut self,
        span: Span<'db>,
        instance: FnInstance<'db>,
        args: ObjPtrList<'db, ThirExpr<'db>>,
    ) -> ThirExprKind<'db> {
        let s = self.session();
        let builder = self.thir_builder();

        ThirExprKind::Call(
            ThirExpr {
                span,
                ty: self
                    .ccx_mut()
                    .export(span, TyKind::FnDef(instance).intern::<Ty<'db>>(s)),
                kind: LateInit::new(ThirExprKind::CreateZst),
            }
            .alloc_obj(builder),
            args,
        )
    }

    pub fn create_thir_unit_ctor(&mut self, span: Span<'db>) -> Obj<'db, ThirExpr<'db>> {
        let s = self.session();
        let builder = self.thir_builder();

        ThirExpr {
            span,
            ty: self.ccx_mut().export(
                span,
                TyKind::Tuple(ListIntern::new_empty(s)).intern::<Ty<'db>>(s),
            ),
            kind: LateInit::new(ThirExprKind::CreateTuple(ObjPtrList::new_iter(builder, []))),
        }
        .alloc_obj(builder)
    }
}

// === Internals === //

trait Confirmable<'db, 'a, 'b>: ObjPointee<'db> {
    type Meta;
    type Body;

    fn create_placeholder(
        bcx: &mut BodyCtxt<'db, 'a, 'b>,
        span: Span<'db>,
        meta: &Self::Meta,
    ) -> Obj<'db, Self>;

    fn init_placeholder(bcx: &mut BodyCtxt<'db, 'a, 'b>, target: Obj<'db, Self>, body: Self::Body);

    fn create_err(
        bcx: &mut BodyCtxt<'db, 'a, 'b>,
        span: Span<'db>,
        err: ErrorGuaranteed,
    ) -> Obj<'db, Self>;
}

impl<'db, 'a, 'b> Confirmable<'db, 'a, 'b> for ThirExpr<'db> {
    type Meta = Ty<'db>;
    type Body = ThirExprKind<'db>;

    fn create_placeholder(
        bcx: &mut BodyCtxt<'db, 'a, 'b>,
        span: Span<'db>,
        meta: &Self::Meta,
    ) -> Obj<'db, Self> {
        let builder = bcx.thir_builder();

        ThirExpr {
            span,
            ty: bcx.ccx_mut().export(span, *meta),
            kind: LateInit::uninit(),
        }
        .alloc_obj(builder)
    }

    fn init_placeholder(bcx: &mut BodyCtxt<'db, 'a, 'b>, target: Obj<'db, Self>, body: Self::Body) {
        let s = bcx.session();
        LateInit::init(s, &target.r(s).kind, body);
    }

    fn create_err(
        bcx: &mut BodyCtxt<'db, 'a, 'b>,
        span: Span<'db>,
        err: ErrorGuaranteed,
    ) -> Obj<'db, Self> {
        let s = bcx.session();
        let builder = bcx.thir_builder();

        ThirExpr {
            span,
            ty: bcx
                .ccx_mut()
                .export(span, TyKind::Error(err).intern::<Ty<'db>>(s)),
            kind: LateInit::new(ThirExprKind::Error(err)),
        }
        .alloc_obj(builder)
    }
}

impl<'db, 'a, 'b> Confirmable<'db, 'a, 'b> for ThirPat<'db> {
    type Meta = Ty<'db>;
    type Body = ThirPatKind<'db>;

    fn create_placeholder(
        bcx: &mut BodyCtxt<'db, 'a, 'b>,
        span: Span<'db>,
        meta: &Self::Meta,
    ) -> Obj<'db, Self> {
        let builder = bcx.thir_builder();

        ThirPat {
            span,
            ty: bcx.ccx_mut().export(span, *meta),
            kind: LateInit::uninit(),
        }
        .alloc_obj(builder)
    }

    fn init_placeholder(bcx: &mut BodyCtxt<'db, 'a, 'b>, target: Obj<'db, Self>, body: Self::Body) {
        let s = bcx.session();
        LateInit::init(s, &target.r(s).kind, body);
    }

    fn create_err(
        bcx: &mut BodyCtxt<'db, 'a, 'b>,
        span: Span<'db>,
        err: ErrorGuaranteed,
    ) -> Obj<'db, Self> {
        let s = bcx.session();
        let builder = bcx.thir_builder();

        ThirPat {
            span,
            ty: bcx
                .ccx_mut()
                .export(span, TyKind::Error(err).intern::<Ty<'db>>(s)),
            kind: LateInit::new(ThirPatKind::Error(err)),
        }
        .alloc_obj(builder)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
enum ConfirmOrder {
    BuildingOutwards,
    BuildingInwards,
}

#[derive_where(Default)]
struct ConfirmMap<'db, 'a, 'b, K, V>
where
    K: ObjPointee<'db>,
    V: Confirmable<'db, 'a, 'b>,
{
    entries: FastHashMap<Obj<'db, K>, ConfirmEntry<'db, 'a, 'b, V>>,
}

#[derive_where(Default)]
struct ConfirmEntry<'db, 'a, 'b, V>
where
    V: Confirmable<'db, 'a, 'b>,
{
    base: Option<ConfirmationBase<'db, 'a, 'b, V>>,
    refinements: Vec<ConfirmRefinement<'db, 'a, 'b, V>>,
    resolution: Option<ConfirmResolution<'db, V>>,
}

struct ConfirmationBase<'db, 'a, 'b, V>
where
    V: Confirmable<'db, 'a, 'b>,
{
    meta: V::Meta,
    func: RcBumpPtr<dyn 'a + Fn(&mut BodyCtxt<'db, 'a, 'b>) -> V::Body>,
}

struct ConfirmRefinement<'db, 'a, 'b, V>
where
    V: Confirmable<'db, 'a, 'b>,
{
    meta: V::Meta,
    func: RcBumpPtr<dyn 'a + Fn(&mut BodyCtxt<'db, 'a, 'b>, Obj<'db, V>) -> V::Body>,
}

#[derive(SalsaValue)]
#[derive_where(Copy, Clone)]
struct ConfirmResolution<'db, V: ObjPointee<'db>> {
    start: Obj<'db, V>,
    end: Obj<'db, V>,
}

impl<'db, 'a, 'b, K, V> ConfirmMap<'db, 'a, 'b, K, V>
where
    K: ObjPointee<'db>,
    V: Confirmable<'db, 'a, 'b>,
{
    fn confirm<FP>(
        bcx: &mut BodyCtxt<'db, 'a, 'b>,
        mut project: FP,
        order: ConfirmOrder,
        hir_span: Span<'db>,
        hir: Obj<'db, K>,
    ) -> ConfirmResolution<'db, V>
    where
        FP: for<'r> FnMut(&'r mut BodyCtxt<'db, 'a, 'b>) -> &'r mut Self,
    {
        let state = project(bcx).entries.entry(hir).or_default();

        if let Some(resolution) = state.resolution {
            return resolution;
        }

        match order {
            ConfirmOrder::BuildingOutwards => {
                // (fallthrough)
            }
            ConfirmOrder::BuildingInwards => {
                state.refinements.reverse();
            }
        }

        let base = state.base.take();
        let refinements = mem::take(&mut state.refinements);

        // Create placeholders for the start and end of the refinement chain to allow for
        // reentrant resolution.
        let start = if let Some(base) = &base {
            V::create_placeholder(bcx, hir_span, &base.meta)
        } else {
            V::create_err(
                bcx,
                hir_span,
                Diag::span_err(hir_span, "never type-checked")
                    .to_delay_bug()
                    .emit(),
            )
        };

        let end = refinements.last().map_or(start, |refinement| {
            V::create_placeholder(bcx, hir_span, &refinement.meta)
        });

        let resolution = ConfirmResolution { start, end };

        project(bcx).entries.get_mut(&hir).unwrap().resolution = Some(resolution);

        // Initialize expressions.
        if let Some(base) = base {
            let body = (base.func)(bcx);
            V::init_placeholder(bcx, start, body);
        }

        let mut prev = start;

        for (idx, refinement) in refinements.iter().enumerate() {
            let body = (refinement.func)(bcx, prev);

            if idx == refinements.len() - 1 {
                V::init_placeholder(bcx, end, body);
            } else {
                prev = V::create_placeholder(bcx, hir_span, &refinement.meta);
                V::init_placeholder(bcx, prev, body);
            }
        }

        resolution
    }

    fn put(
        &mut self,
        arena: Rc<Bump>,
        hir: Obj<'db, K>,
        meta: V::Meta,
        f: impl 'a + FnOnce(&mut BodyCtxt<'db, 'a, 'b>) -> V::Body,
    ) {
        let state = self.entries.entry(hir).or_default();

        assert!(state.base.is_none());

        state.base = Some(ConfirmationBase {
            meta,
            func: {
                let f = Cell::new(Some(f));

                RcBumpPtr::map::<dyn 'a + Fn(&mut BodyCtxt<'db, 'a, 'b>) -> V::Body>(
                    RcBumpPtr::new(arena, move |bcx: &mut BodyCtxt<'db, 'a, 'b>| -> V::Body {
                        f.take().unwrap()(bcx)
                    }),
                    |v| v,
                )
            },
        });
    }

    fn refine(
        &mut self,
        arena: Rc<Bump>,
        hir: Obj<'db, K>,
        meta: V::Meta,
        f: impl 'a + FnOnce(&mut BodyCtxt<'db, 'a, 'b>, Obj<'db, V>) -> V::Body,
    ) {
        let state = self.entries.entry(hir).or_default();

        state.refinements.push(ConfirmRefinement {
            meta,
            func: {
                let f = Cell::new(Some(f));

                RcBumpPtr::map::<dyn 'a + Fn(&mut BodyCtxt<'db, 'a, 'b>, Obj<'db, V>) -> V::Body>(
                    RcBumpPtr::new(
                        arena,
                        move |bcx: &mut BodyCtxt<'db, 'a, 'b>, base: Obj<'db, V>| -> V::Body {
                            f.take().unwrap()(bcx, base)
                        },
                    ),
                    |v| v,
                )
            },
        });
    }
}
