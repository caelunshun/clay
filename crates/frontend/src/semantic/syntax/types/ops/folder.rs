use crate::{
    semantic::syntax::{
        AdtInstance, FnInstance, FnInstanceInner, FnOwner, HrtbBinder, HrtbDebruijnDef,
        HrtbDebruijnDefList, HrtbProjection, Re, TraitClause, TraitClauseList, TraitInstance,
        TraitParam, TraitParamList, TraitSpec, Ty, TyKind, TyList, TyOrRe, TyOrReList, UniversalTy,
        UniversalTyProj, UniversalTyProjInner,
    },
    utils::{
        bump::ScratchBump,
        salsa::{ListIntern, ValueIntern as _, ValueInternExt as _},
    },
};
use balsa::Session;
use bumpalo::collections::Vec as BumpVec;
use std::convert::Infallible;

// === Helpers === //

fn super_interned_list<'db, F, L>(folder: &mut F, values: L) -> Result<L, F::Error>
where
    F: ?Sized + TyFolder<'db>,
    L: ListIntern<'db, Value: TyFoldable<'db>>,
{
    let s = folder.session();
    let scratch_bump = ScratchBump::default();

    let mut out = BumpVec::with_capacity_in(values.r(s).len(), &scratch_bump);

    for &value in values.r(s) {
        out.push(folder.fold_fallible(value)?);
    }

    Ok(L::new_slice(s, &out))
}

// === Core traits === //

pub trait TyFoldable<'db>: Sized + Copy {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>;

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>;
}

pub trait TyFolder<'db> {
    type Error;

    fn session(&self) -> &'db Session;

    // === Clauses === //

    fn fold_clause_list(
        &mut self,
        clauses: TraitClauseList<'db>,
    ) -> Result<TraitClauseList<'db>, Self::Error> {
        self.super_fallible(clauses)
    }

    fn fold_clause(&mut self, clause: TraitClause<'db>) -> Result<TraitClause<'db>, Self::Error> {
        self.super_fallible(clause)
    }

    fn fold_param_list(
        &mut self,
        params: TraitParamList<'db>,
    ) -> Result<TraitParamList<'db>, Self::Error> {
        self.super_fallible(params)
    }

    fn fold_param(&mut self, param: TraitParam<'db>) -> Result<TraitParam<'db>, Self::Error> {
        self.super_fallible(param)
    }

    // === Instances === //

    fn fold_trait_spec(&mut self, spec: TraitSpec<'db>) -> Result<TraitSpec<'db>, Self::Error> {
        self.super_fallible(spec)
    }

    fn fold_trait_instance(
        &mut self,
        instance: TraitInstance<'db>,
    ) -> Result<TraitInstance<'db>, Self::Error> {
        self.super_fallible(instance)
    }

    fn fold_adt_instance(
        &mut self,
        instance: AdtInstance<'db>,
    ) -> Result<AdtInstance<'db>, Self::Error> {
        self.super_fallible(instance)
    }

    fn fold_hrtb_projection(
        &mut self,
        projection: HrtbProjection<'db>,
    ) -> Result<HrtbProjection<'db>, Self::Error> {
        self.super_fallible(projection)
    }

    fn fold_fn_instance(
        &mut self,
        instance: FnInstance<'db>,
    ) -> Result<FnInstance<'db>, Self::Error> {
        self.super_fallible(instance)
    }

    fn fold_fn_owner(&mut self, owner: FnOwner<'db>) -> Result<FnOwner<'db>, Self::Error> {
        self.super_fallible(owner)
    }

    // === Types === //

    fn fold_ty_or_re(&mut self, ty_or_re: TyOrRe<'db>) -> Result<TyOrRe<'db>, Self::Error> {
        self.super_fallible(ty_or_re)
    }

    fn fold_ty_or_re_list(
        &mut self,
        list: TyOrReList<'db>,
    ) -> Result<TyOrReList<'db>, Self::Error> {
        self.super_fallible(list)
    }

    fn fold_ty_list(&mut self, list: TyList<'db>) -> Result<TyList<'db>, Self::Error> {
        self.super_fallible(list)
    }

    fn fold_re(&mut self, re: Re) -> Result<Re, Self::Error> {
        self.super_fallible(re)
    }

    fn fold_ty(&mut self, ty: Ty<'db>) -> Result<Ty<'db>, Self::Error> {
        self.super_fallible(ty)
    }

    // === Universals === //

    fn fold_universal(&mut self, ty: UniversalTy<'db>) -> Result<UniversalTy<'db>, Self::Error> {
        self.super_fallible(ty)
    }

    // No default implementation to force consumers to ensure that the folder properly handles the
    // peculiar semantics of `UniversalTyProj`. See its documentation for details.
    fn fold_universal_proj(
        &mut self,
        projection: UniversalTyProj<'db>,
    ) -> Result<UniversalTyProj<'db>, Self::Error>;

    // === Binders === //

    fn fold_hrtb_binder(
        &mut self,
        binder: HrtbBinder<'db>,
    ) -> Result<HrtbBinder<'db>, Self::Error> {
        self.super_fallible(binder)
    }

    fn fold_hrtb_debruijn_def_list(
        &mut self,
        defs: HrtbDebruijnDefList<'db>,
    ) -> Result<HrtbDebruijnDefList<'db>, Self::Error> {
        self.super_fallible(defs)
    }

    fn fold_hrtb_debruijn_def(
        &mut self,
        defs: HrtbDebruijnDef<'db>,
    ) -> Result<HrtbDebruijnDef<'db>, Self::Error> {
        self.super_fallible(defs)
    }
}

// === Extensions === //

pub trait TyFolderExt<'db>: TyFolder<'db> {
    fn fold_fallible<T: TyFoldable<'db>>(&mut self, value: T) -> Result<T, Self::Error> {
        T::fold_raw(value, self)
    }

    fn super_fallible<T: TyFoldable<'db>>(&mut self, value: T) -> Result<T, Self::Error> {
        T::super_raw(value, self)
    }
}

impl<'db, T: ?Sized + TyFolder<'db>> TyFolderExt<'db> for T {}

pub trait TyFolderInfallibleExt<'db>: TyFolder<'db, Error = Infallible> {
    fn fold<T: TyFoldable<'db>>(&mut self, value: T) -> T {
        let Ok(v) = self.fold_fallible(value);
        v
    }

    fn super_<T: TyFoldable<'db>>(&mut self, value: T) -> T {
        let Ok(v) = self.super_fallible(value);
        v
    }
}

impl<'db, T: ?Sized + TyFolder<'db, Error = Infallible>> TyFolderInfallibleExt<'db> for T {}

// === Clauses === //

impl<'db> TyFoldable<'db> for TraitClauseList<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_clause_list(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        super_interned_list(folder, me)
    }
}

impl<'db> TyFoldable<'db> for TraitClause<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_clause(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        Ok(match me {
            TraitClause::Outlives(dir, ty_or_re) => {
                TraitClause::Outlives(dir, folder.fold_fallible(ty_or_re)?)
            }
            TraitClause::Trait(spec) => TraitClause::Trait(folder.fold_fallible(spec)?),
        })
    }
}

impl<'db> TyFoldable<'db> for TraitParamList<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_param_list(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        super_interned_list(folder, me)
    }
}

impl<'db> TyFoldable<'db> for TraitParam<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_param(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        Ok(match me {
            TraitParam::Equals(ty_or_re) => TraitParam::Equals(folder.fold_fallible(ty_or_re)?),
            TraitParam::Unspecified(clauses) => {
                TraitParam::Unspecified(folder.fold_fallible(clauses)?)
            }
        })
    }
}

// === Instances === //

impl<'db> TyFoldable<'db> for TraitSpec<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_trait_spec(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let TraitSpec { def, params } = me;

        Ok(TraitSpec {
            def,
            params: folder.fold_fallible(params)?,
        })
    }
}

impl<'db> TyFoldable<'db> for TraitInstance<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_trait_instance(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let TraitInstance { def, params } = me;

        Ok(TraitInstance {
            def,
            params: folder.fold_fallible(params)?,
        })
    }
}

impl<'db> TyFoldable<'db> for AdtInstance<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_adt_instance(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let AdtInstance { def, params } = me;

        Ok(AdtInstance {
            def,
            params: folder.fold_fallible(params)?,
        })
    }
}

impl<'db> TyFoldable<'db> for HrtbProjection<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_hrtb_projection(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let HrtbProjection {
            target,
            spec,
            assoc_idx,
        } = me;

        Ok(HrtbProjection {
            target: folder.fold_fallible(target)?,
            spec: folder.fold_fallible(spec)?,
            assoc_idx,
        })
    }
}

impl<'db> TyFoldable<'db> for FnInstance<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_fn_instance(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let s = folder.session();

        let FnInstanceInner { owner, early_args } = *me.r(s);

        Ok(FnInstanceInner {
            owner: folder.fold_fallible(owner)?,
            early_args: match early_args {
                Some(early_args) => Some(folder.fold_fallible(early_args)?),
                None => None,
            },
        }
        .intern(s))
    }
}

impl<'db> TyFoldable<'db> for FnOwner<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_fn_owner(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        match me {
            FnOwner::Item(def) => Ok(FnOwner::Item(def)),
            FnOwner::Trait {
                instance,
                self_ty,
                method_idx,
            } => Ok(FnOwner::Trait {
                instance: folder.fold_fallible(instance)?,
                self_ty: folder.fold_fallible(self_ty)?,
                method_idx,
            }),
            FnOwner::Inherent {
                self_ty,
                block,
                method_idx,
            } => Ok(FnOwner::Inherent {
                self_ty: folder.fold_fallible(self_ty)?,
                block,
                method_idx,
            }),
            FnOwner::AdtCtor(ctor) => Ok(FnOwner::AdtCtor(ctor)),
        }
    }
}

// === Types === //

impl<'db> TyFoldable<'db> for TyOrRe<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_ty_or_re(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        Ok(match me {
            TyOrRe::Re(re) => TyOrRe::Re(folder.fold_fallible(re)?),
            TyOrRe::Ty(ty) => TyOrRe::Ty(folder.fold_fallible(ty)?),
        })
    }
}

impl<'db> TyFoldable<'db> for TyOrReList<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_ty_or_re_list(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        super_interned_list(folder, me)
    }
}

impl<'db> TyFoldable<'db> for TyList<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_ty_list(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        super_interned_list(folder, me)
    }
}

impl<'db> TyFoldable<'db> for Re {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_re(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        match me {
            Re::Gc | Re::Error(_) | Re::HrtbVar(_) | Re::InferVar(_) | Re::UniversalVar(_) => {
                // (dead end)
                _ = folder;
                Ok(me)
            }
        }
    }
}

impl<'db> TyFoldable<'db> for Ty<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_ty(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let s = folder.session();

        let kind = match *me.r(s) {
            TyKind::Simple(_) | TyKind::Error(_) | TyKind::HrtbVar(_) | TyKind::InferVar(_) => {
                // (dead end)
                *me.r(s)
            }
            TyKind::Universal(universal) => TyKind::Universal(folder.fold_fallible(universal)?),
            TyKind::Reference(re, muta, pointee) => TyKind::Reference(
                folder.fold_fallible(re)?,
                muta,
                folder.fold_fallible(pointee)?,
            ),
            TyKind::FnDef(def) => TyKind::FnDef(folder.fold_fallible(def)?),
            TyKind::Adt(instance) => TyKind::Adt(folder.fold_fallible(instance)?),
            TyKind::HrtbProjection(projection) => {
                TyKind::HrtbProjection(folder.fold_fallible(projection)?)
            }
            TyKind::Trait(re, muta, clause_list) => TyKind::Trait(
                folder.fold_fallible(re)?,
                muta,
                folder.fold_fallible(clause_list)?,
            ),
            TyKind::Tuple(tys) => TyKind::Tuple(folder.fold_fallible(tys)?),
        };

        Ok(kind.intern(s))
    }
}

// === Universals === //

impl<'db> TyFoldable<'db> for UniversalTy<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_universal(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        match me {
            UniversalTy::Root(_var) => {
                // (dead-end)
                Ok(me)
            }
            UniversalTy::Projection(projection) => {
                Ok(UniversalTy::Projection(folder.fold_fallible(projection)?))
            }
        }
    }
}

impl<'db> TyFoldable<'db> for UniversalTyProj<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_universal_proj(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let s = folder.session();

        let UniversalTyProjInner {
            target,
            as_spec,
            assoc_idx,
            cache_idx,
        } = *me.r(s);

        Ok(UniversalTyProjInner {
            target: folder.fold_fallible(target)?,
            as_spec: folder.fold_fallible(as_spec)?,
            assoc_idx,
            cache_idx,
        }
        .intern(s))
    }
}

// === Binders === //

impl<'db> TyFoldable<'db> for HrtbBinder<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_hrtb_binder(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let HrtbBinder { defs, inner } = me;

        Ok(HrtbBinder {
            defs: folder.fold_fallible(defs)?,
            inner: folder.fold_fallible(inner)?,
        })
    }
}

impl<'db> TyFoldable<'db> for HrtbDebruijnDefList<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_hrtb_debruijn_def_list(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        super_interned_list(folder, me)
    }
}

impl<'db> TyFoldable<'db> for HrtbDebruijnDef<'db> {
    fn fold_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        folder.fold_hrtb_debruijn_def(me)
    }

    fn super_raw<F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'db>,
    {
        let HrtbDebruijnDef {
            span,
            name,
            kind,
            clauses,
        } = me;

        Ok(HrtbDebruijnDef {
            span,
            name,
            kind,
            clauses: folder.fold_fallible(clauses)?,
        })
    }
}
