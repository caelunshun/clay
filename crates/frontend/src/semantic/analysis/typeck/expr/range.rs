use crate::{
    parse::ast::AstRangeLimits,
    semantic::{
        analysis::typeck::driver::BodyCtxt,
        syntax::{
            AdtInstance, AdtItem, Divergence, DivergenceAnd, DivergenceJoin, HirRangeExpr,
            LangItems, Ty, TyKind, TyOrRe,
        },
    },
    utils::salsa::{ListIntern, ListInternExt as _, ValueInternExt as _},
};
use balsa::Obj;
use salsa::SalsaValue;

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum CheckedRangeExpr<'db> {
    Full,
    RangeFrom(Ty<'db>),
    RangeTo(Ty<'db>),
    Range(Ty<'db>),
    RangeToInclusive(Ty<'db>),
    RangeInclusive(Ty<'db>),
}

impl<'db> CheckedRangeExpr<'db> {
    pub fn elem_ty(self) -> Option<Ty<'db>> {
        match self {
            CheckedRangeExpr::RangeFrom(ty)
            | CheckedRangeExpr::RangeTo(ty)
            | CheckedRangeExpr::Range(ty)
            | CheckedRangeExpr::RangeToInclusive(ty)
            | CheckedRangeExpr::RangeInclusive(ty) => Some(ty),
            CheckedRangeExpr::Full => None,
        }
    }

    pub fn lang_item(self, lang_items: &LangItems<'db>) -> Obj<'db, AdtItem<'db>> {
        match self {
            CheckedRangeExpr::Full => lang_items.range_full().unwrap(),
            CheckedRangeExpr::RangeFrom(_) => lang_items.range_from().unwrap(),
            CheckedRangeExpr::RangeTo(_) => lang_items.range_to().unwrap(),
            CheckedRangeExpr::Range(_) => lang_items.range().unwrap(),
            CheckedRangeExpr::RangeToInclusive(_) => lang_items.range_to_inclusive().unwrap(),
            CheckedRangeExpr::RangeInclusive(_) => lang_items.range_inclusive().unwrap(),
        }
    }

    pub fn range_ty(self, bcx: &mut BodyCtxt<'db, '_, '_>) -> Ty<'db> {
        let s = bcx.session();
        let lang_items = bcx.lang_items();

        TyKind::Adt(AdtInstance {
            def: self.lang_item(lang_items),
            params: match self.elem_ty() {
                Some(ty) => TyOrRe::Ty(ty).intern_single(s),
                None => ListIntern::new_empty(s),
            },
        })
        .intern(s)
    }
}

impl<'db> BodyCtxt<'db, '_, '_> {
    pub fn check_range_expr(
        &mut self,
        expr: HirRangeExpr<'db>,
    ) -> DivergenceAnd<CheckedRangeExpr<'db>> {
        let mut divergence = Divergence::MayDiverge;

        let HirRangeExpr { low, high, limits } = expr;

        let ty = match (low, high) {
            (None, None) => None,
            (None, Some(rhs)) => Some(self.check_expr(rhs, None).and_do(&mut divergence)),
            (Some(lhs), None) => Some(self.check_expr(lhs, None).and_do(&mut divergence)),
            (Some(lhs), Some(rhs)) => Some(
                self.check_exprs_equate([lhs, rhs], DivergenceJoin::Sequential)
                    .and_do(&mut divergence),
            ),
        };

        let expr = match (low, high, limits) {
            (None, None, AstRangeLimits::HalfOpen) => CheckedRangeExpr::Full,
            (Some(_), None, AstRangeLimits::HalfOpen) => CheckedRangeExpr::RangeFrom(ty.unwrap()),
            (None, Some(_), AstRangeLimits::HalfOpen) => CheckedRangeExpr::RangeTo(ty.unwrap()),
            (Some(_), Some(_), AstRangeLimits::HalfOpen) => CheckedRangeExpr::Range(ty.unwrap()),
            (None, Some(_), AstRangeLimits::Closed) => {
                CheckedRangeExpr::RangeToInclusive(ty.unwrap())
            }
            (Some(_), Some(_), AstRangeLimits::Closed) => {
                CheckedRangeExpr::RangeInclusive(ty.unwrap())
            }
            (_, None, AstRangeLimits::Closed) => {
                unreachable!()
            }
        };

        DivergenceAnd::new(expr, divergence)
    }
}
