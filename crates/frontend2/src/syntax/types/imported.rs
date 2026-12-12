use crate::{
    base::{ErrorGuaranteed, Span, SpanHashable, Symbol},
    intern_list, symbol,
    syntax::{
        func::{FnItem, LocalNameIdent, MirPlace},
        types::{
            AdtCtor, AdtItem, FloatKind, HrtbDebruijn, ImplItem, IntKind, Mutability,
            RegionGeneric, RelationDirection, SigHrtbBinder, SigTraitClause, SimpleTyKind,
            TraitItem, TyOrReKind, TypeGeneric,
        },
    },
    utils::salsa::InternList as _,
};
use balsa::{LateInit, Obj, ObjList, SalsaValueType as _, Session, salsa_value_type};
use index_vec::define_index_type;
use salsa::SalsaValue;
use std::fmt;

// === Type === //

intern_list! {
    pub TyOrReList = TyOrRe<'db>;
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum TyOrRe<'db> {
    Re(Re),
    Ty(Ty<'db>),
}

impl fmt::Debug for TyOrRe<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TyOrRe::Re(re) => re.fmt(f),
            TyOrRe::Ty(ty) => ty.fmt(f),
        }
    }
}

impl<'db> TyOrRe<'db> {
    pub fn kind(self) -> TyOrReKind {
        match self {
            TyOrRe::Re(_) => TyOrReKind::Re,
            TyOrRe::Ty(_) => TyOrReKind::Ty,
        }
    }

    pub fn as_re(self) -> Option<Re> {
        match self {
            TyOrRe::Re(v) => Some(v),
            TyOrRe::Ty(_) => None,
        }
    }

    pub fn as_ty(self) -> Option<Ty<'db>> {
        match self {
            TyOrRe::Ty(v) => Some(v),
            TyOrRe::Re(_) => None,
        }
    }

    pub fn unwrap_re(self) -> Re {
        self.as_re().unwrap()
    }

    pub fn unwrap_ty(self) -> Ty<'db> {
        self.as_ty().unwrap()
    }
}

impl<'db> From<Ty<'db>> for TyOrRe<'db> {
    fn from(value: Ty<'db>) -> Self {
        TyOrRe::Ty(value)
    }
}

impl<'db> From<Re> for TyOrRe<'db> {
    fn from(value: Re) -> Self {
        TyOrRe::Re(value)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum Re {
    /// The top region type. Essentially, this pointer is either managed by the garbage collector or
    /// lives for the entire duration of the program.
    Gc,

    /// An generic region variable within an HRTB binder (e.g. the `'a` in the type
    /// `Foo<'a>` in the clause `for<'a> Foo<'a>`).
    ///
    /// These regions always show up under a binder. To liberate a binder, these regions are
    /// instantiated into a `UniversalVar` or an `InferVar` during trait obligation checking
    /// depending on how the HRTB is being used.
    ///
    /// These are indexed using debruijn indices.
    HrtbVar(HrtbDebruijn),

    /// An internal lifetime parameter within the body.
    InferVar(InferReVar),

    /// A universally-quantified lifetime parameter.
    UniversalVar(UniversalReVar),

    Error(ErrorGuaranteed),
}

impl Re {
    pub const ERASED: Re = Re::InferVar(InferReVar::ERASED);
}

intern_list! {
    pub TyList = Ty<'db>;
}

#[salsa::interned(debug)]
pub struct Ty<'db> {
    #[returns(copy)]
    pub kind: TyKind<'db>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum TyKind<'db> {
    /// A simple primitive non-composite type living for `'gc`.
    Simple(SimpleTyKind),

    /// A reference type.
    Reference(Re, Mutability, Ty<'db>),

    /// An instantiation of an ADT.
    Adt(AdtInstance<'db>),

    /// A `&'re dyn Trait` object.
    Trait(Re, Mutability, TraitClauseList<'db>),

    /// A tuple.
    Tuple(TyList<'db>),

    /// A statically-known function type. This can be coerced into a functional interface.
    FnDef(FnInstance<'db>),

    /// An generic type variable within an HRTB binder (e.g. the `T` in the type
    /// `Foo<T>` in the clause `for<T> Foo<T>`).
    ///
    /// These types always show up under a binder. To liberate a binder, these types are
    /// instantiated into a `UniversalVar` or an `InferVar` during trait obligation checking
    /// depending on how the HRTB is being used.
    ///
    /// These are indexed using debruijn indices.
    HrtbVar(HrtbDebruijn),

    /// An unresolved projection within an HRTB binder.
    HrtbProjection(HrtbProjection<'db>),

    /// An inference variable.
    InferVar(InferTyVar),

    /// An universal type.
    Universal(UniversalTy<'db>),

    Error(ErrorGuaranteed),
}

impl<'db> TyKind<'db> {
    pub fn intern(self, db: &'db Session) -> Ty<'db> {
        Ty::new(db, self)
    }
}

// === Universals === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum UniversalTy<'db> {
    Root(UniversalTyRoot),
    Projection(UniversalTyProj<'db>),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum UniversalTyOrReRoot {
    Ty(UniversalTyRoot),
    Re(Re),
}

define_index_type! {
    pub struct UniversalTyRoot = u32;
}

define_index_type! {
    pub struct UniversalReVar = u32;
}

define_index_type! {
    pub struct DynSiteIdx = u32;
}

#[derive(Debug, Copy, Clone)]
pub enum UniversalTyRootSourceInfo<'db> {
    /// A universal derived from a generic parameter.
    Root(Obj<'db, TypeGeneric<'db>>),

    /// A universal derived from the process of `.use`'ing a `dyn Trait`-object. It is the
    /// responsibility of the borrow-checker using the inference context to ensure that no code may
    /// use this universal type until the `.use` call for this site has occurred and that no objects
    /// which explicitly mention this universal or any of its derived projections are live between
    /// multiple calls to the same `.use` for a given site. This allows us to analyze this situation
    /// isomorphically to as if we had forced each `.use` expression to call a higher-ranked
    /// function generic over all possible of a given `dyn Trait`'s underlying types, making it
    /// sound.
    UsedDyn { span: Span<'db>, site: DynSiteIdx },

    /// A universally instantiated HRTB variable for use in solving.
    InstantiatedHrtb(Symbol<'db>),

    /// A `Self` type for well-formedness checking.
    WfTraitSelf,

    /// An instantiation of a universal reflexively implementing all the traits in a
    /// `SigTraitClause` list for the purposes of WF-checking such a list.
    WfReflexive {
        clauses: ObjList<'db, SigTraitClause<'db>>,
    },

    /// A universal instantiation of an HRTB parameter for the purposes of WF-checking an HRTB
    /// binder.
    WfHrtbUniversal {
        binder: SigHrtbBinder<'db>,
        idx: u32,
    },
}

#[derive(Debug, Copy, Clone)]
pub enum UniversalReVarSourceInfo<'db> {
    Root(Obj<'db, RegionGeneric<'db>>),
    UniversalTyRepr(UniversalTy<'db>),
    InstantiatedHrtbVar,
    HrtbWf {
        binder: SigHrtbBinder<'db>,
        idx: u32,
    },
    MirPlace(MirPlace<'db>),
    UnitTest(&'static str),
}

define_index_type! {
    pub struct UniversalTyProjIdx = u32;
}

#[salsa::interned(debug)]
pub struct UniversalTyProj<'db> {
    #[returns(copy)]
    pub interned: UniversalTyProjInner<'db>,
}

/// A universally-quantified projection of an associated type belonging to another
/// universally-quantified type.
///
/// This contains both in-band information describing the actual projection (i.e. target type,
/// trait spec, and associated type index) and a `cache_idx` tying the projection to an out-of-band
/// structure in the `ClauseCx` describing the direct clauses inherited from its parent's
/// constraints and an elaboration state.
///
/// Keeping these two sources of information in sync is important! In particular, folders must
/// ensure that they do not accidentally perform a substitution that changes the identity of the
/// projection without also updating its `cache_idx`. By default, visitors and folders will visit
/// the types inside a `UniversalTyProj`. To reduce risk, however, the `fold_universal_proj` method
/// of the folder is left without a default implementation so users must opt-in to this structural
/// folding behavior by calling `super_`.
///
/// This dual in-band and out-of-band structure ensures that...
///
/// - `UnifyCx` can properly unify projection types using the in-band information (e.g. unifying
///   `<T as Foo<'_, i32>>::Out` and `<T as Foo<'a, _>>::Out` will unify the regions and the type
///   parameters if `T` implements `for<'a, T> Foo<'a, T, Out: {left unbound}>`).
///
///    In particular, it ensures that the context can...
///
///    - Perform the occurs check with its visitor.
///    - Properly normalize projection types.
///
/// - `ClauseCx`'s `oblige_impl` obligation can be easily implemented.
///
///   Each elaboration request is tied to the universal's `UniversalTyProjIdx`, which was
///   pre-initialized with the direct clauses from the parent universal which need to be elaborated.
///   These requests spawn obligations which attempt to make progress towards fully elaborating the
///   universal's clauses.
///
///   We *could* do this without a `cache_idx` but that would require us to...
///
///   - Spawn elaboration requests for each interned instance of a `UniversalTyProj` so elaboration
///     requests could be duplicated if a `UniversalTyProj` is normalized to some equivalent form.
///
///   - Determine the direct clauses of the type by scanning through the parent universal's clause
///     list and figuring out which associated type universal this type should unify with, which
///     would require some awkward logic.
///
///     We don't want to store these direct clauses as part of the `UniversalTyProj` itself since
///     doing so would...
///
///     a) be just as error-prone as the out-of-band information because, in both cases, we'd have
///        to ensure that the type defining information and auxiliary information are kept in
///        sync.
///     b) make it impossible to create universal projections with direct clauses that point to
///        themself.
///
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct UniversalTyProjInner<'db> {
    /// The base universal out of which we're projecting this universal.
    ///
    /// This field must be updated in tandem with `cache_idx`.
    pub target: UniversalTy<'db>,

    /// The specification as which this projection was instantiated. All associated parameters are
    /// expected to be left `Unspecified`.
    ///
    /// This field must be updated in tandem with `cache_idx`.
    pub as_spec: TraitSpec<'db>,

    /// The index of the associated type we're projecting.
    ///
    /// This field must be updated in tandem with `cache_idx`.
    pub assoc_idx: u32,

    /// An ID for projection's state containing its pre-initialized direct clauses, debug info, and
    /// cached elaboration. This should not be considered as relevant to unification since multiple
    /// projections spawned in multiple places may still unify to one another.
    pub cache_idx: UniversalTyProjIdx,
}

impl<'db> UniversalTyProjInner<'db> {
    pub fn intern(self, db: &'db Session) -> UniversalTyProj<'db> {
        UniversalTyProj::new(db, self)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct AdtInstance<'db> {
    pub def: Obj<'db, AdtItem<'db>>,
    pub params: TyOrReList<'db>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct HrtbProjection<'db> {
    pub target: Ty<'db>,
    pub spec: TraitSpec<'db>,
    pub assoc_idx: u32,
}

// === Trait === //

intern_list! {
    pub ListOfTraitClauseList = TraitClauseList<'db>;

    /// A trait clause with multiple parts (e.g. `'a + Foo<u32> + Bar<Item = Baz>`).
    pub TraitClauseList = TraitClause<'db>;
}

/// A single trait clause (e.g. `'a` or `Trait<'re1, Ty1, Ty2, AssocA = Ty3, AssocC = Ty4>`).
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum TraitClause<'db> {
    Outlives(RelationDirection, TyOrRe<'db>),
    Trait(HrtbBinder<'db>),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct HrtbBinder<'db> {
    pub defs: HrtbDebruijnDefList<'db>,
    pub inner: TraitSpec<'db>,
}

intern_list! {
    pub HrtbDebruijnDefList = HrtbDebruijnDef<'db>;
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct HrtbDebruijnDef<'db> {
    pub span: SpanHashable<'db>,
    pub name: Symbol<'db>,
    pub kind: TyOrReKind,
    pub clauses: TraitClauseList<'db>,
}

intern_list! {
    pub TraitParamList = TraitParam<'db>;
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum TraitParam<'db> {
    Equals(TyOrRe<'db>),
    Unspecified(TraitClauseList<'db>),
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TraitSpec<'db> {
    pub def: Obj<'db, TraitItem<'db>>,
    pub params: TraitParamList<'db>,
}

impl<'db> fmt::Debug for TraitSpec<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|db| {
            let this = salsa_value_type!(for<'db> TraitSpec<'db>).adjust_lt(*self);

            f.debug_struct("TraitSpec")
                .field("def", &this.def.r(db).item.r(db).name.unwrap().text)
                .field("params", &this.params)
                .finish()
        })
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TraitInstance<'db> {
    pub def: Obj<'db, TraitItem<'db>>,
    pub params: TyOrReList<'db>,
}

impl<'db> fmt::Debug for TraitInstance<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|db| {
            let this = salsa_value_type!(for<'db> TraitInstance<'db>).adjust_lt(*self);

            f.debug_struct("TraitInstance")
                .field("def", &this.def.r(db).item.r(db).name.unwrap().text)
                .field("params", &this.params)
                .finish()
        })
    }
}

impl<'db> TraitInstance<'db> {
    pub fn to_spec(self, db: &'db Session) -> TraitSpec<'db> {
        TraitSpec {
            def: self.def,
            params: self.params.map(db, TraitParam::Equals),
        }
    }
}

// === FnInstance === //

#[salsa::interned(debug)]
pub struct FnInstance {
    #[returns(copy)]
    pub interned: FnInstanceInner<'db>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct FnInstanceInner<'db> {
    pub owner: FnOwner<'db>,

    /// If the user provides an explicit set of generic arguments to a function, this will be
    /// `Some`. Otherwise, the function is allowed to range over all generic instantiations of that
    /// function.
    pub early_args: Option<TyOrReList<'db>>,
}

impl<'db> FnInstanceInner<'db> {
    pub fn intern(self, db: &'db Session) -> FnInstance<'db> {
        FnInstance::new(db, self)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum FnOwner<'db> {
    Item(Obj<'db, FnItem<'db>>),
    Trait {
        instance: TraitSpec<'db>,
        self_ty: Ty<'db>,
        method_idx: u32,
    },
    Inherent {
        self_ty: Ty<'db>,
        block: Obj<'db, ImplItem<'db>>,
        method_idx: u32,
    },
    AdtCtor(Obj<'db, AdtCtor<'db>>),
}

#[derive(Debug, Copy, Clone)]
pub struct InstantiatedFnSig<'db> {
    pub args: TyList<'db>,
    pub ret_ty: Ty<'db>,
}

// === Infer Var === //

define_index_type! {
    pub struct InferReVar = u32;
}

impl InferReVar {
    pub const ERASED: InferReVar = InferReVar {
        _raw: InferReVar::MAX_INDEX as u32,
    };
}

define_index_type! {
    pub struct InferTyVar = u32;
}

#[derive(Debug, Clone)]
pub enum InferTyVarSourceInfo<'db> {
    LateAssocElabPlaceholder,
    HrtbLhsInstantiation {
        span: Span<'db>,
        clauses: LateInit<TraitClauseList<'db>>,
    },
    Projection {
        self_ty: Ty<'db>,
        spec: TraitSpec<'db>,
        idx: u32,
    },
    DirectlyImported {
        span: Span<'db>,
    },
    TraitParam {
        trait_: Obj<'db, TraitItem<'db>>,
        idx: u32,
    },
    ImplBlockParam {
        block: Obj<'db, ImplItem<'db>>,
        idx: u32,
    },
    LateBoundFnGeneric {
        instance: FnInstance<'db>,
        idx: u32,
    },
    Local {
        name: LocalNameIdent<'db>,
    },
    FunctionArgs {
        span: Span<'db>,
    },
    FunctionRetVal {
        span: Span<'db>,
    },
    MethodReceiver {
        span: Span<'db>,
    },
    OverloadedResult {
        span: Span<'db>,
    },
    Literal {
        span: Span<'db>,
    },
    ForLoopElem {
        span: Span<'db>,
    },
    IndexInput {
        span: Span<'db>,
    },
    IndexOutput {
        span: Span<'db>,
    },
    LoopDemand {
        span: Span<'db>,
    },
    HoleInfer {
        span: Span<'db>,
    },
    PatType {
        span: Span<'db>,
    },
    EmptyArrayElem {
        span: Span<'db>,
    },
    UnifyHelper,
    DerefHelper,
    MethodLookupHelper,
}

bitflags::bitflags! {
    #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
    pub struct SimpleTySet: u16 {
        // Categories

        /// Types which could be a `UniversalVar`.
        const MAYBE_UNIVERSAL = Self::OTHER.bits();

        const UNSIGNED_INT = Self::U8.bits() | Self::U16.bits() | Self::U32.bits() | Self::U64.bits();
        const SIGNED_INT = Self::I8.bits() | Self::I16.bits() | Self::I32.bits() | Self::I64.bits();
        const INT = Self::UNSIGNED_INT.bits() | Self::SIGNED_INT.bits();
        const FLOAT = Self::F32.bits() | Self::F64.bits();
        const NUM = Self::INT.bits() | Self::FLOAT.bits();
        const SIGNED_NUM = Self::SIGNED_INT.bits() | Self::FLOAT.bits();

        // Variants

        const OTHER = 1 << 0;
        const U8 = 1 << 1;
        const U16 = 1 << 2;
        const U32 = 1 << 3;
        const U64 = 1 << 4;
        const I8 = 1 << 5;
        const I16 = 1 << 6;
        const I32 = 1 << 7;
        const I64 = 1 << 8;
        const F32 = 1 << 9;
        const F64 = 1 << 10;

        // Not used for inference. We just reuse the `SimpleTySet` machinery to simplify
        // arithmetic checking.
        const BOOL = 1 << 11;
        const CHAR = 1 << 12;
    }
}

impl SimpleTySet {
    pub fn names<'db>(self, db: &'db Session) -> Vec<Symbol<'db>> {
        let mut names = Vec::new();
        let mut bits = self.bits();

        while bits != 0 {
            let curr = 1 << bits.trailing_zeros();
            bits ^= curr;

            match SimpleTySet::from_bits_retain(curr) {
                SimpleTySet::OTHER => {
                    // (ignored)
                }
                SimpleTySet::U8 => names.push(symbol!(db, "u8")),
                SimpleTySet::U16 => names.push(symbol!(db, "u16")),
                SimpleTySet::U32 => names.push(symbol!(db, "u32")),
                SimpleTySet::U64 => names.push(symbol!(db, "u64")),
                SimpleTySet::I8 => names.push(symbol!(db, "i8")),
                SimpleTySet::I16 => names.push(symbol!(db, "i16")),
                SimpleTySet::I32 => names.push(symbol!(db, "i32")),
                SimpleTySet::I64 => names.push(symbol!(db, "i64")),
                SimpleTySet::F32 => names.push(symbol!(db, "f32")),
                SimpleTySet::F64 => names.push(symbol!(db, "f64")),
                SimpleTySet::BOOL => names.push(symbol!(db, "bool")),
                SimpleTySet::CHAR => names.push(symbol!(db, "char")),

                v => unreachable!("{v:?}"),
            }
        }

        names
    }

    pub fn can_accept_type<'db>(self, ty: Ty<'db>, db: &'db Session) -> bool {
        match ty.kind(db) {
            TyKind::Simple(SimpleTyKind::Uint(IntKind::S8)) => self.contains(SimpleTySet::U8),
            TyKind::Simple(SimpleTyKind::Uint(IntKind::S16)) => self.contains(SimpleTySet::U16),
            TyKind::Simple(SimpleTyKind::Uint(IntKind::S32)) => self.contains(SimpleTySet::U32),
            TyKind::Simple(SimpleTyKind::Uint(IntKind::S64)) => self.contains(SimpleTySet::U64),
            TyKind::Simple(SimpleTyKind::Int(IntKind::S8)) => self.contains(SimpleTySet::I8),
            TyKind::Simple(SimpleTyKind::Int(IntKind::S16)) => self.contains(SimpleTySet::I16),
            TyKind::Simple(SimpleTyKind::Int(IntKind::S32)) => self.contains(SimpleTySet::I32),
            TyKind::Simple(SimpleTyKind::Int(IntKind::S64)) => self.contains(SimpleTySet::I64),
            TyKind::Simple(SimpleTyKind::Float(FloatKind::S32)) => self.contains(SimpleTySet::F32),
            TyKind::Simple(SimpleTyKind::Float(FloatKind::S64)) => self.contains(SimpleTySet::F64),
            TyKind::Simple(SimpleTyKind::Bool) => self.contains(SimpleTySet::BOOL),
            TyKind::Simple(SimpleTyKind::Char) => self.contains(SimpleTySet::CHAR),

            TyKind::Reference(_, _, _)
            | TyKind::Adt(_)
            | TyKind::Trait(_, _, _)
            | TyKind::Tuple(_)
            | TyKind::FnDef(_)
            | TyKind::HrtbVar(_)
            | TyKind::HrtbProjection(_)
            | TyKind::Universal(_)
            | TyKind::Simple(SimpleTyKind::Str | SimpleTyKind::Never)
            | TyKind::Error(_) => self.contains(SimpleTySet::OTHER),

            TyKind::InferVar(_) => unreachable!(),
        }
    }

    pub fn to_unique_type<'db>(self, db: &'db Session) -> Option<Ty<'db>> {
        if self.bits().count_ones() != 1 {
            return None;
        }

        let kind = match SimpleTySet::from_bits_retain(1 << self.bits().trailing_zeros()) {
            SimpleTySet::OTHER => None,
            SimpleTySet::U8 => Some(SimpleTyKind::Uint(IntKind::S8)),
            SimpleTySet::U16 => Some(SimpleTyKind::Uint(IntKind::S16)),
            SimpleTySet::U32 => Some(SimpleTyKind::Uint(IntKind::S32)),
            SimpleTySet::U64 => Some(SimpleTyKind::Uint(IntKind::S64)),
            SimpleTySet::I8 => Some(SimpleTyKind::Int(IntKind::S8)),
            SimpleTySet::I16 => Some(SimpleTyKind::Int(IntKind::S16)),
            SimpleTySet::I32 => Some(SimpleTyKind::Int(IntKind::S32)),
            SimpleTySet::I64 => Some(SimpleTyKind::Int(IntKind::S64)),
            SimpleTySet::F32 => Some(SimpleTyKind::Float(FloatKind::S32)),
            SimpleTySet::F64 => Some(SimpleTyKind::Float(FloatKind::S64)),
            SimpleTySet::BOOL => Some(SimpleTyKind::Bool),
            SimpleTySet::CHAR => Some(SimpleTyKind::Char),

            v => unreachable!("{v:?}"),
        }?;

        Some(TyKind::Simple(kind).intern(db))
    }

    pub fn to_infer_fallback<'db>(self, s: &'db Session) -> Option<Ty<'db>> {
        if self.intersects(SimpleTySet::I32) {
            return Some(TyKind::Simple(SimpleTyKind::Int(IntKind::S32)).intern(s));
        }

        if self.intersects(SimpleTySet::I64) {
            return Some(TyKind::Simple(SimpleTyKind::Int(IntKind::S64)).intern(s));
        }

        if self.intersects(SimpleTySet::U32) {
            return Some(TyKind::Simple(SimpleTyKind::Uint(IntKind::S32)).intern(s));
        }

        if self.intersects(SimpleTySet::U64) {
            return Some(TyKind::Simple(SimpleTyKind::Uint(IntKind::S64)).intern(s));
        }

        if self.intersects(SimpleTySet::F32) {
            return Some(TyKind::Simple(SimpleTyKind::Float(FloatKind::S32)).intern(s));
        }

        if self.intersects(SimpleTySet::F64) {
            return Some(TyKind::Simple(SimpleTyKind::Float(FloatKind::S64)).intern(s));
        }

        None
    }
}
