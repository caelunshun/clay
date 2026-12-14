use crate::{
    semantic::syntax::{
        AdtInstance, FnInstance, FnInstanceInner, FnOwner, HrtbBinder, HrtbDebruijnDef,
        HrtbDebruijnDefList, HrtbProjection, Re, TraitClause, TraitClauseList, TraitInstance,
        TraitParam, TraitParamList, TraitSpec, Ty, TyKind, TyList, TyOrRe, TyOrReList, UniversalTy,
        UniversalTyProj, UniversalTyProjInner,
    },
    utils::salsa::{ListIntern as _, ValueIntern as _},
};
use balsa::Session;
use std::{convert::Infallible, ops::ControlFlow};

// === Core traits === //

pub trait TyVisitable<'db>: Sized {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>;

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>;
}

pub trait TyVisitor<'db> {
    type Break;

    fn session(&self) -> &'db Session;

    // === Clauses === //

    fn visit_clause_list(&mut self, clauses: TraitClauseList<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(clauses)
    }

    fn visit_clause(&mut self, clause: TraitClause<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(clause)
    }

    fn visit_param_list(&mut self, params: TraitParamList<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(params)
    }

    fn visit_param(&mut self, param: TraitParam<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(param)
    }

    // === Instances === //

    fn visit_trait_spec(&mut self, spec: TraitSpec<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(spec)
    }

    fn visit_trait_instance(&mut self, instance: TraitInstance<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(instance)
    }

    fn visit_adt_instance(&mut self, instance: AdtInstance<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(instance)
    }

    fn visit_hrtb_projection(
        &mut self,
        projection: HrtbProjection<'db>,
    ) -> ControlFlow<Self::Break> {
        self.walk_fallible(projection)
    }

    fn visit_fn_instance(&mut self, instance: FnInstance<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(instance)
    }

    fn visit_fn_owner(&mut self, owner: FnOwner<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(owner)
    }

    // === Types === //

    fn visit_ty_or_re(&mut self, ty_or_re: TyOrRe<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(ty_or_re)
    }

    fn visit_ty_or_re_list(&mut self, list: TyOrReList<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(list)
    }

    fn visit_ty_list(&mut self, list: TyList<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(list)
    }

    fn visit_re(&mut self, re: Re) -> ControlFlow<Self::Break> {
        self.walk_fallible(re)
    }

    fn visit_ty(&mut self, ty: Ty<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(ty)
    }

    // === Universals === //

    fn visit_universal(&mut self, ty: UniversalTy<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(ty)
    }

    fn visit_universal_projection(
        &mut self,
        projection: UniversalTyProj<'db>,
    ) -> ControlFlow<Self::Break> {
        self.walk_fallible(projection)
    }

    // === Binders === //

    fn visit_hrtb_binder(&mut self, binder: HrtbBinder<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(binder)
    }

    fn visit_hrtb_debruijn_def_list(
        &mut self,
        defs: HrtbDebruijnDefList<'db>,
    ) -> ControlFlow<Self::Break> {
        self.walk_fallible(defs)
    }

    fn visit_hrtb_debruijn_def(&mut self, defs: HrtbDebruijnDef<'db>) -> ControlFlow<Self::Break> {
        self.walk_fallible(defs)
    }
}

// === Extensions === //

pub trait TyVisitorExt<'db>: TyVisitor<'db> {
    fn visit_fallible<T: TyVisitable<'db>>(&mut self, value: T) -> ControlFlow<Self::Break> {
        T::visit_raw(value, self)
    }

    fn walk_fallible<T: TyVisitable<'db>>(&mut self, value: T) -> ControlFlow<Self::Break> {
        T::walk_raw(value, self)
    }
}

impl<'db, T: ?Sized + TyVisitor<'db>> TyVisitorExt<'db> for T {}

pub trait TyVisitorInfallibleExt<'db>: TyVisitor<'db, Break = Infallible> {
    fn visit<T: TyVisitable<'db>>(&mut self, value: T) {
        ControlFlow::Continue(()) = self.visit_fallible(value)
    }

    fn walk<T: TyVisitable<'db>>(&mut self, value: T) {
        ControlFlow::Continue(()) = self.walk_fallible(value)
    }
}

impl<'db, T: ?Sized + TyVisitor<'db, Break = Infallible>> TyVisitorInfallibleExt<'db> for T {}

// === Clauses === //

impl<'db> TyVisitable<'db> for TraitClauseList<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_clause_list(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();

        for &clause in me.r(s) {
            visitor.visit_fallible(clause)?;
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for TraitClause<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_clause(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        match me {
            TraitClause::Outlives(_dir, ty_or_re) => {
                visitor.visit_fallible(ty_or_re)?;
            }
            TraitClause::Trait(spec) => {
                visitor.visit_fallible(spec)?;
            }
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for TraitParamList<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_param_list(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();

        for &param in me.r(s) {
            visitor.visit_fallible(param)?;
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for TraitParam<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_param(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        match me {
            TraitParam::Equals(ty_or_re) => {
                visitor.visit_fallible(ty_or_re)?;
            }
            TraitParam::Unspecified(clauses) => {
                visitor.visit_fallible(clauses)?;
            }
        }

        ControlFlow::Continue(())
    }
}

// === Instances === //

impl<'db> TyVisitable<'db> for TraitSpec<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_trait_spec(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let TraitSpec { def: _, params } = me;
        visitor.visit_fallible(params)?;

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for TraitInstance<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_trait_instance(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let TraitInstance { def: _, params } = me;
        visitor.visit_fallible(params)?;

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for AdtInstance<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_adt_instance(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let AdtInstance { def: _, params } = me;
        visitor.visit_fallible(params)?;

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for HrtbProjection<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_hrtb_projection(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let HrtbProjection {
            target,
            spec,
            assoc_idx: _,
        } = me;

        visitor.visit_fallible(target)?;
        visitor.visit_fallible(spec)?;

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for FnInstance<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_fn_instance(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();
        let FnInstanceInner { owner, early_args } = *me.r(s);

        visitor.visit_fallible(owner)?;

        if let Some(early_args) = early_args {
            visitor.visit_fallible(early_args)?;
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for FnOwner<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_fn_owner(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        match me {
            FnOwner::Item(_) | FnOwner::AdtCtor(_) => {
                // (dead end)
            }
            FnOwner::Trait {
                instance,
                self_ty,
                method_idx: _,
            } => {
                visitor.visit_fallible(instance)?;
                visitor.visit_fallible(self_ty)?;
            }
            FnOwner::Inherent {
                self_ty,
                block: _,
                method_idx: _,
            } => {
                visitor.visit_fallible(self_ty)?;
            }
        }

        ControlFlow::Continue(())
    }
}

// === Types === //

impl<'db> TyVisitable<'db> for TyOrRe<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_ty_or_re(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        match me {
            TyOrRe::Re(re) => visitor.visit_fallible(re),
            TyOrRe::Ty(ty) => visitor.visit_fallible(ty),
        }
    }
}

impl<'db> TyVisitable<'db> for TyOrReList<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_ty_or_re_list(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();

        for &ty_or_re in me.r(s) {
            visitor.visit_fallible(ty_or_re)?;
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for TyList<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_ty_list(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();

        for &ty in me.r(s) {
            visitor.visit_fallible(ty)?;
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for Re {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_re(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        match me {
            Re::Gc | Re::Error(_) | Re::HrtbVar(_) | Re::InferVar(_) | Re::UniversalVar(_) => {
                _ = visitor;
                // (dead end)
            }
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for Ty<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_ty(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();

        match *me.r(s) {
            TyKind::Simple(_) | TyKind::Error(_) | TyKind::HrtbVar(_) | TyKind::InferVar(_) => {
                // (dead end)
            }
            TyKind::Universal(universal) => {
                visitor.visit_fallible(universal)?;
            }
            TyKind::Reference(re, _muta, pointee) => {
                visitor.visit_fallible(re)?;
                visitor.visit_fallible(pointee)?;
            }
            TyKind::FnDef(instance) => {
                visitor.visit_fallible(instance)?;
            }
            TyKind::Adt(instance) => {
                visitor.visit_fallible(instance)?;
            }
            TyKind::HrtbProjection(projection) => {
                visitor.visit_fallible(projection)?;
            }
            TyKind::Trait(re, _muta, clause_list) => {
                visitor.visit_fallible(re)?;
                visitor.visit_fallible(clause_list)?;
            }
            TyKind::Tuple(tys) => {
                visitor.visit_fallible(tys)?;
            }
        }

        ControlFlow::Continue(())
    }
}

// === Universals === //

impl<'db> TyVisitable<'db> for UniversalTy<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_universal(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        match me {
            UniversalTy::Root(_var) => {
                // (dead_end)
            }
            UniversalTy::Projection(projection) => {
                visitor.visit_fallible(projection)?;
            }
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for UniversalTyProj<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_universal_projection(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();
        let UniversalTyProjInner {
            target,
            as_spec,
            assoc_idx: _,
            cache_idx: _,
        } = *me.r(s);

        visitor.visit_fallible(target)?;
        visitor.visit_fallible(as_spec)?;

        ControlFlow::Continue(())
    }
}

// === Binders === //

impl<'db> TyVisitable<'db> for HrtbBinder<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_hrtb_binder(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let HrtbBinder { defs: kind, inner } = me;

        visitor.visit_fallible(kind)?;
        visitor.visit_fallible(inner)?;

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for HrtbDebruijnDefList<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_hrtb_debruijn_def_list(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let s = visitor.session();

        for &elem in me.r(s) {
            visitor.visit_fallible(elem)?;
        }

        ControlFlow::Continue(())
    }
}

impl<'db> TyVisitable<'db> for HrtbDebruijnDef<'db> {
    fn visit_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        visitor.visit_hrtb_debruijn_def(me)
    }

    fn walk_raw<V>(me: Self, visitor: &mut V) -> ControlFlow<V::Break>
    where
        V: ?Sized + TyVisitor<'db>,
    {
        let HrtbDebruijnDef {
            span: _,
            name: _,
            kind: _,
            clauses,
        } = me;

        visitor.visit_fallible(clauses)?;

        ControlFlow::Continue(())
    }
}
