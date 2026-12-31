use crate::{
    syntax::types::{
        AdtInstance, FnInstance, FnInstanceInner, FnIdOwner, HrtbBinder, HrtbDebruijnDef,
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

fn super_interned_list<'sess, F, L>(folder: &mut F, values: L) -> Result<L, F::Error>
where
    F: ?Sized + TyFolder<'sess>,
    L: ListIntern<Value: TyFoldable>,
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

pub trait TyFoldable: Sized + Copy {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>;

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>;
}

pub trait TyFolder<'sess> {
    type Error;

    fn session(&self) -> &'sess Session;

    // === Clauses === //

    fn fold_clause_list(
        &mut self,
        clauses: TraitClauseList,
    ) -> Result<TraitClauseList, Self::Error> {
        self.super_fallible(clauses)
    }

    fn fold_clause(&mut self, clause: TraitClause) -> Result<TraitClause, Self::Error> {
        self.super_fallible(clause)
    }

    fn fold_param_list(&mut self, params: TraitParamList) -> Result<TraitParamList, Self::Error> {
        self.super_fallible(params)
    }

    fn fold_param(&mut self, param: TraitParam) -> Result<TraitParam, Self::Error> {
        self.super_fallible(param)
    }

    // === Instances === //

    fn fold_trait_spec(&mut self, spec: TraitSpec) -> Result<TraitSpec, Self::Error> {
        self.super_fallible(spec)
    }

    fn fold_trait_instance(
        &mut self,
        instance: TraitInstance,
    ) -> Result<TraitInstance, Self::Error> {
        self.super_fallible(instance)
    }

    fn fold_adt_instance(&mut self, instance: AdtInstance) -> Result<AdtInstance, Self::Error> {
        self.super_fallible(instance)
    }

    fn fold_hrtb_projection(
        &mut self,
        projection: HrtbProjection,
    ) -> Result<HrtbProjection, Self::Error> {
        self.super_fallible(projection)
    }

    fn fold_fn_instance(&mut self, instance: FnInstance) -> Result<FnInstance, Self::Error> {
        self.super_fallible(instance)
    }

    fn fold_fn_owner(&mut self, owner: FnIdOwner) -> Result<FnIdOwner, Self::Error> {
        self.super_fallible(owner)
    }

    // === Types === //

    fn fold_ty_or_re(&mut self, ty_or_re: TyOrRe) -> Result<TyOrRe, Self::Error> {
        self.super_fallible(ty_or_re)
    }

    fn fold_ty_or_re_list(&mut self, list: TyOrReList) -> Result<TyOrReList, Self::Error> {
        self.super_fallible(list)
    }

    fn fold_ty_list(&mut self, list: TyList) -> Result<TyList, Self::Error> {
        self.super_fallible(list)
    }

    fn fold_re(&mut self, re: Re) -> Result<Re, Self::Error> {
        self.super_fallible(re)
    }

    fn fold_ty(&mut self, ty: Ty) -> Result<Ty, Self::Error> {
        self.super_fallible(ty)
    }

    // === Universals === //

    fn fold_universal(&mut self, ty: UniversalTy) -> Result<UniversalTy, Self::Error> {
        self.super_fallible(ty)
    }

    // No default implementation to force consumers to ensure that the folder properly handles the
    // peculiar semantics of `UniversalTyProj`. See its documentation for details.
    fn fold_universal_proj(
        &mut self,
        projection: UniversalTyProj,
    ) -> Result<UniversalTyProj, Self::Error>;

    // === Binders === //

    fn fold_hrtb_binder(&mut self, binder: HrtbBinder) -> Result<HrtbBinder, Self::Error> {
        self.super_fallible(binder)
    }

    fn fold_hrtb_debruijn_def_list(
        &mut self,
        defs: HrtbDebruijnDefList,
    ) -> Result<HrtbDebruijnDefList, Self::Error> {
        self.super_fallible(defs)
    }

    fn fold_hrtb_debruijn_def(
        &mut self,
        defs: HrtbDebruijnDef,
    ) -> Result<HrtbDebruijnDef, Self::Error> {
        self.super_fallible(defs)
    }
}

// === Extensions === //

pub trait TyFolderExt<'sess>: TyFolder<'sess> {
    fn fold_fallible<T: TyFoldable>(&mut self, value: T) -> Result<T, Self::Error> {
        T::fold_raw(value, self)
    }

    fn super_fallible<T: TyFoldable>(&mut self, value: T) -> Result<T, Self::Error> {
        T::super_raw(value, self)
    }
}

impl<'sess, T: ?Sized + TyFolder<'sess>> TyFolderExt<'sess> for T {}

pub trait TyFolderInfallibleExt<'sess>: TyFolder<'sess, Error = Infallible> {
    fn fold<T: TyFoldable>(&mut self, value: T) -> T {
        let Ok(v) = self.fold_fallible(value);
        v
    }

    fn super_<T: TyFoldable>(&mut self, value: T) -> T {
        let Ok(v) = self.super_fallible(value);
        v
    }
}

impl<'sess, T: ?Sized + TyFolder<'sess, Error = Infallible>> TyFolderInfallibleExt<'sess> for T {}

// === Clauses === //

impl TyFoldable for TraitClauseList {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_clause_list(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        super_interned_list(folder, me)
    }
}

impl TyFoldable for TraitClause {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_clause(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        Ok(match me {
            TraitClause::Outlives(dir, ty_or_re) => {
                TraitClause::Outlives(dir, folder.fold_fallible(ty_or_re)?)
            }
            TraitClause::Trait(spec) => TraitClause::Trait(folder.fold_fallible(spec)?),
        })
    }
}

impl TyFoldable for TraitParamList {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_param_list(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        super_interned_list(folder, me)
    }
}

impl TyFoldable for TraitParam {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_param(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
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

impl TyFoldable for TraitSpec {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_trait_spec(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        let TraitSpec { def, params } = me;

        Ok(TraitSpec {
            def,
            params: folder.fold_fallible(params)?,
        })
    }
}

impl TyFoldable for TraitInstance {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_trait_instance(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        let TraitInstance { def, params } = me;

        Ok(TraitInstance {
            def,
            params: folder.fold_fallible(params)?,
        })
    }
}

impl TyFoldable for AdtInstance {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_adt_instance(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        let AdtInstance { def, params } = me;

        Ok(AdtInstance {
            def,
            params: folder.fold_fallible(params)?,
        })
    }
}

impl TyFoldable for HrtbProjection {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_hrtb_projection(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        let HrtbProjection {
            target,
            as_spec: spec,
            assoc_idx,
        } = me;

        Ok(HrtbProjection {
            target: folder.fold_fallible(target)?,
            as_spec: folder.fold_fallible(spec)?,
            assoc_idx,
        })
    }
}

impl TyFoldable for FnInstance {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_fn_instance(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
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

impl TyFoldable for FnIdOwner {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_fn_owner(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        match me {
            FnIdOwner::Item(def) => Ok(FnIdOwner::Item(def)),
            FnIdOwner::Trait {
                instance,
                self_ty,
                method_idx,
            } => Ok(FnIdOwner::Trait {
                instance: folder.fold_fallible(instance)?,
                self_ty: folder.fold_fallible(self_ty)?,
                method_idx,
            }),
            FnIdOwner::Inherent {
                self_ty,
                block,
                method_idx,
            } => Ok(FnIdOwner::Inherent {
                self_ty: folder.fold_fallible(self_ty)?,
                block,
                method_idx,
            }),
            FnIdOwner::AdtCtor(ctor) => Ok(FnIdOwner::AdtCtor(ctor)),
        }
    }
}

// === Types === //

impl TyFoldable for TyOrRe {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_ty_or_re(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        Ok(match me {
            TyOrRe::Re(re) => TyOrRe::Re(folder.fold_fallible(re)?),
            TyOrRe::Ty(ty) => TyOrRe::Ty(folder.fold_fallible(ty)?),
        })
    }
}

impl TyFoldable for TyOrReList {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_ty_or_re_list(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        super_interned_list(folder, me)
    }
}

impl TyFoldable for TyList {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_ty_list(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        super_interned_list(folder, me)
    }
}

impl TyFoldable for Re {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_re(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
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

impl TyFoldable for Ty {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_ty(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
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

impl TyFoldable for UniversalTy {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_universal(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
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

impl TyFoldable for UniversalTyProj {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_universal_proj(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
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

impl TyFoldable for HrtbBinder {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_hrtb_binder(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        let HrtbBinder { defs, inner } = me;

        Ok(HrtbBinder {
            defs: folder.fold_fallible(defs)?,
            inner: folder.fold_fallible(inner)?,
        })
    }
}

impl TyFoldable for HrtbDebruijnDefList {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_hrtb_debruijn_def_list(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        super_interned_list(folder, me)
    }
}

impl TyFoldable for HrtbDebruijnDef {
    fn fold_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
    {
        folder.fold_hrtb_debruijn_def(me)
    }

    fn super_raw<'sess, F>(me: Self, folder: &mut F) -> Result<Self, F::Error>
    where
        F: ?Sized + TyFolder<'sess>,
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
