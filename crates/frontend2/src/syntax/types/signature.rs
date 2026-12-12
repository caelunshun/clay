use crate::{
    base::{ErrorGuaranteed, Span, SpanHashable, Symbol},
    syntax::{
        func::FnItem,
        types::{
            AdtCtor, AdtItem, DynSiteIdx, HrtbDebruijn, ImplItem, Mutability, RegionGeneric,
            RelationDirection, SimpleTyKind, TraitItem, TyOrReKind, TypeAliasItem, TypeGeneric,
        },
    },
};
use balsa::{
    Obj, ObjBuilder, ObjList, ObjPointee as _, ObjPtrList, SalsaValueType, Session, obj_pointee,
    salsa_value_type,
};
use salsa::SalsaValue;
use std::fmt;

// === Type === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigGenericList<'db> {
    pub segment_span: SpanHashable<'db>,
    pub elems: SigTyOrReList<'db>,
}

pub type SigTyOrReList<'db> = ObjList<'db, SigTyOrRe<'db>>;

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum SigTyOrRe<'db> {
    Re(SigRe<'db>),
    Ty(SigTy<'db>),
}

obj_pointee!(SigTyOrRe<'db>);

impl<'db> fmt::Debug for SigTyOrRe<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SigTyOrRe::Re(re) => re.fmt(f),
            SigTyOrRe::Ty(ty) => ty.fmt(f),
        }
    }
}

impl<'db> SigTyOrRe<'db> {
    pub fn span(self, db: &'db Session) -> Span<'db> {
        match self {
            SigTyOrRe::Re(re) => re.span.inner(),
            SigTyOrRe::Ty(ty) => ty.r(db).span.inner(),
        }
    }
}

impl<'db> SigTyOrRe<'db> {
    pub fn kind(self) -> TyOrReKind {
        match self {
            SigTyOrRe::Re(_) => TyOrReKind::Re,
            SigTyOrRe::Ty(_) => TyOrReKind::Ty,
        }
    }

    pub fn as_re(self) -> Option<SigRe<'db>> {
        match self {
            SigTyOrRe::Re(v) => Some(v),
            SigTyOrRe::Ty(_) => None,
        }
    }

    pub fn as_ty(self) -> Option<SigTy<'db>> {
        match self {
            SigTyOrRe::Ty(v) => Some(v),
            SigTyOrRe::Re(_) => None,
        }
    }

    pub fn unwrap_re(self) -> SigRe<'db> {
        self.as_re().unwrap()
    }

    pub fn unwrap_ty(self) -> SigTy<'db> {
        self.as_ty().unwrap()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigRe<'db> {
    pub span: SpanHashable<'db>,
    pub kind: SigReKind<'db>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum SigReKind<'db> {
    /// The top region type. Essentially, this pointer is either managed by the garbage collector or
    /// lives for the entire duration of the program.
    Gc,

    /// A higher-ranked region variable within an HRTB binder (e.g. the `'a` in the type `Foo<'a>`
    /// in the clause `for<'a> Foo<'a>`).
    HrtbVar(HrtbDebruijn),

    /// An internal lifetime parameter within the body.
    Infer,

    /// An instantiated generic lifetime parameter.
    Generic(Obj<'db, RegionGeneric<'db>>),

    Error(ErrorGuaranteed),
}

impl<'db> SigReKind<'db> {
    pub fn wrap(self, span: Span<'db>) -> SigRe<'db> {
        SigRe {
            span: span.to_hashable(),
            kind: self,
        }
    }
}

pub type SigTy<'db> = Obj<'db, SigTyInner<'db>>;
pub type SigTyList<'db> = ObjPtrList<'db, SigTyInner<'db>>;

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigTyInner<'db> {
    pub span: SpanHashable<'db>,
    pub kind: SigTyKind<'db>,
}

obj_pointee!(SigTyInner<'db>);

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum SigTyKind<'db> {
    /// The `Self` type.
    SelfTy,

    /// A reference to a type-generic.
    Generic(Obj<'db, TypeGeneric<'db>>),

    /// A universal obtained by calling `.use` on a `dyn Trait`-object. The actual universals are
    /// spawned by the consumer of the inference context and passed as part of the import
    /// environment so that it can substitute them in for `UsedDyn` instances. Export logic,
    /// meanwhile, automatically turns universals with a `UniversalTyRootSourceInfo` of `UsedDyn`
    /// into such a `UsedDyn` instance.
    UsedDyn(DynSiteIdx),

    /// A request to create an inference variable (e.g. `_`).
    Infer,

    /// A request to expand a type alias.
    Alias(Obj<'db, TypeAliasItem<'db>>, SigGenericList<'db>),

    /// A request to expand a projection of a trait.
    Project(SigProjectType<'db>),

    /// A simple primitive non-composite type living for `'gc`.
    Simple(SimpleTyKind),

    /// A reference type.
    Reference(SigRe<'db>, Mutability, SigTy<'db>),

    /// An instantiation of an ADT.
    Adt(SigAdtInstance<'db>),

    /// A `&'re dyn Trait` object.
    Trait(SigRe<'db>, Mutability, SigTraitClauseList<'db>),

    /// A tuple.
    Tuple(SigTyList<'db>),

    /// A higher-ranked type variable within an HRTB binder (e.g. the `T` in the type `Foo<T>` in
    /// the clause `for<T> Foo<T>`).
    HrtbVar(HrtbDebruijn),

    /// A reference to a function instance. Generally only present in exported types.
    FnDef(SigFnInstance<'db>),

    Error(ErrorGuaranteed),
}

impl<'db> SigTyKind<'db> {
    pub fn wrap(self, builder: &ObjBuilder<'db>, span: Span<'db>) -> SigTy<'db> {
        SigTyInner {
            span: span.to_hashable(),
            kind: self,
        }
        .alloc_obj(builder)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigAdtInstance<'db> {
    pub def: Obj<'db, AdtItem<'db>>,
    pub params: SigGenericList<'db>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigFnInstance<'db> {
    pub span: SpanHashable<'db>,
    pub owner: SigFnOwner<'db>,
    pub early_args: Option<SigGenericList<'db>>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum SigFnOwner<'db> {
    Item(Obj<'db, FnItem<'db>>),
    Trait {
        instance: SigTraitSpec<'db>,
        self_ty: SigTy<'db>,
        method_idx: u32,
    },
    Inherent {
        self_ty: SigTy<'db>,
        block: Obj<'db, ImplItem<'db>>,
        method_idx: u32,
    },
    AdtCtor(Obj<'db, AdtCtor<'db>>),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigProjectType<'db> {
    pub target: SigTy<'db>,
    pub spec: SigTraitSpec<'db>,
    pub assoc_span: SpanHashable<'db>,
    pub assoc_idx: u32,
}

// === Trait === //

/// A trait clause with multiple parts (e.g. `'a + Foo<u32> + Bar<Item = Baz>`).
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigTraitClauseList<'db> {
    pub span: SpanHashable<'db>,
    pub elems: ObjList<'db, SigTraitClause<'db>>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigTraitClause<'db> {
    pub span: SpanHashable<'db>,
    pub kind: SigTraitClauseKind<'db>,
}

obj_pointee!(SigTraitClause<'db>);

/// A single trait clause (e.g. `'a` or `Trait<'re1, Ty1, Ty2, AssocA = Ty3, AssocC = Ty4>`).
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum SigTraitClauseKind<'db> {
    Outlives(RelationDirection, SigTyOrRe<'db>),
    Trait(SigHrtbBinder<'db>),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigHrtbBinder<'db> {
    pub defs_span: SpanHashable<'db>,
    pub defs: SigHrtbDebruijnDefList<'db>,
    pub inner: SigTraitSpec<'db>,
}

pub type SigHrtbDebruijnDefList<'db> = ObjList<'db, SigHrtbDebruijnDef<'db>>;

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigHrtbDebruijnDef<'db> {
    pub span: SpanHashable<'db>,
    pub name: Symbol<'db>,
    pub kind: TyOrReKind,
    pub clauses: SigTraitClauseList<'db>,
}

obj_pointee!(SigHrtbDebruijnDef<'db>);

pub type SigTraitParamList<'db> = ObjList<'db, SigTraitParam<'db>>;

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigTraitParam<'db> {
    pub span: SpanHashable<'db>,
    pub kind: SigTraitParamKind<'db>,
}

obj_pointee!(SigTraitParam<'db>);

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum SigTraitParamKind<'db> {
    Equals(SigTyOrRe<'db>),
    Unspecified(SigTraitClauseList<'db>),
}

impl<'db> SigTraitParamKind<'db> {
    pub fn wrap(self, span: SpanHashable<'db>) -> SigTraitParam<'db> {
        SigTraitParam { span, kind: self }
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigTraitSpec<'db> {
    pub span: SpanHashable<'db>,
    pub def: Obj<'db, TraitItem<'db>>,
    pub params: SigTraitParamList<'db>,
}

impl<'db> fmt::Debug for SigTraitSpec<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|db| {
            let this = salsa_value_type!(for<'db> SigTraitSpec<'db>).adjust_lt(*self);

            f.debug_struct("TraitSpec")
                .field("def", &this.def.r(db).item.r(db).name.unwrap().text)
                .field("params", &this.params)
                .finish()
        })
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SigTraitInstance<'db> {
    pub span: SpanHashable<'db>,
    pub def: Obj<'db, TraitItem<'db>>,
    pub params: SigGenericList<'db>,
}

impl<'db> fmt::Debug for SigTraitInstance<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|db| {
            let this = salsa_value_type!(for<'db> SigTraitInstance<'db>).adjust_lt(*self);

            f.debug_struct("TraitInstance")
                .field("def", &this.def.r(db).item.r(db).name.unwrap().text)
                .field("params", &this.params)
                .finish()
        })
    }
}
