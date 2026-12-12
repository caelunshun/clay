use crate::{
    base::{HasSpan, Span, SpanHashable, Symbol},
    build_hir::modules::ItemPathFmt,
    symbol,
    syntax::{
        ast::{Ident, Lifetime},
        def::{Item, Visibility},
        func::FnDef,
        types::{
            AdtInstance, SigTraitClauseList, SigTraitInstance, SigTy, Ty, TyKind, TyOrReKind,
            TyOrReList,
        },
    },
};
use balsa::{
    LateInit, Obj, ObjBuilder, ObjPointee as _, SalsaValueType, Session, obj_pointee,
    salsa_value_type,
};
use clay_core::FastHashMap;
use derive_where::derive_where;
use index_vec::{IndexVec, define_index_type};
use salsa::SalsaValue;
use std::fmt;

// === Adt Items === //

#[derive(Clone, SalsaValue)]
pub struct AdtItem<'db> {
    pub item: Obj<'db, Item<'db>>,
    pub generics: Obj<'db, GenericBinder<'db>>,
    pub kind: LateInit<AdtKind<'db>>,
}

obj_pointee!(AdtItem<'db>);

impl<'db> fmt::Debug for AdtItem<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|db| {
            let item = salsa_value_type!(for<'db> Obj<'db, Item<'db>>).adjust_lt(self.item);
            f.debug_tuple("AdtItem").field(&item.r(db).path).finish()
        })
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AdtKind<'db> {
    Struct(Obj<'db, AdtKindStruct<'db>>),
    Enum(Obj<'db, AdtKindEnum<'db>>),
}

impl<'db> AdtKind<'db> {
    pub fn as_enum(self) -> Option<Obj<'db, AdtKindEnum<'db>>> {
        match self {
            AdtKind::Enum(def) => Some(def),
            AdtKind::Struct(_) => None,
        }
    }

    pub fn as_struct(self) -> Option<Obj<'db, AdtKindStruct<'db>>> {
        match self {
            AdtKind::Struct(def) => Some(def),
            AdtKind::Enum(_) => None,
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AdtKindStruct<'db> {
    pub adt: Obj<'db, AdtItem<'db>>,
    pub ctor: LateInit<Obj<'db, AdtCtor<'db>>>,
}

obj_pointee!(AdtKindStruct<'db>);

#[derive(Debug, Clone, SalsaValue)]
pub struct AdtKindEnum<'db> {
    pub adt: Obj<'db, AdtItem<'db>>,

    #[salsa_value(unsafe(prove(Obj<'db, AdtEnumVariant<'db>>: SalsaValue)))]
    pub variants: LateInit<IndexVec<AdtEnumVariantIdx, Obj<'db, AdtEnumVariant<'db>>>>,

    #[salsa_value(unsafe(prove(Symbol<'db>: SalsaValue)))]
    pub by_name: LateInit<FastHashMap<Symbol<'db>, AdtEnumVariantIdx>>,
}

obj_pointee!(AdtKindEnum<'db>);

define_index_type! {
    pub struct AdtEnumVariantIdx = u32;
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AdtEnumVariant<'db> {
    pub owner: Obj<'db, AdtKindEnum<'db>>,
    pub span: Span<'db>,
    pub idx: AdtEnumVariantIdx,
    pub ident: Ident<'db>,
    pub ctor: LateInit<Obj<'db, AdtCtor<'db>>>,
}

obj_pointee!(AdtEnumVariant<'db>);

// === Adt Constructor === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AdtCtorOwner<'db> {
    Struct(Obj<'db, AdtKindStruct<'db>>),
    EnumVariant(Obj<'db, AdtEnumVariant<'db>>),
}

impl<'db> AdtCtorOwner<'db> {
    pub fn bare_identified_what(self, db: &'db Session) -> String {
        match self {
            AdtCtorOwner::Struct(struct_) => {
                format!(
                    "struct `{}`",
                    struct_.r(db).adt.r(db).item.r(db).display_path(db),
                )
            }
            AdtCtorOwner::EnumVariant(variant) => format!(
                "enum variant `{}::{}`",
                variant
                    .r(db)
                    .owner
                    .r(db)
                    .adt
                    .r(db)
                    .item
                    .r(db)
                    .display_path(db),
                variant.r(db).ident.text,
            ),
        }
    }

    pub fn bare_whats(self, db: &'db Session) -> Symbol<'db> {
        match self {
            AdtCtorOwner::Struct(..) => symbol!(db, "`struct`s"),
            AdtCtorOwner::EnumVariant(..) => symbol!(db, "`enum` variants"),
        }
    }

    pub fn path(&self, s: &'db Session) -> ItemPathFmt<'db> {
        self.item(s).r(s).item.r(s).display_path(s)
    }

    pub fn item(self, s: &'db Session) -> Obj<'db, AdtItem<'db>> {
        match self {
            AdtCtorOwner::Struct(def) => def.r(s).adt,
            AdtCtorOwner::EnumVariant(def) => def.r(s).owner.r(s).adt,
        }
    }
}

define_index_type! {
    pub struct AdtCtorFieldIdx = u32;
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AdtCtor<'db> {
    pub owner: AdtCtorOwner<'db>,
    pub syntax: AdtCtorSyntax<'db>,

    #[salsa_value(unsafe(prove(AdtCtorField<'db>: SalsaValue)))]
    pub fields: IndexVec<AdtCtorFieldIdx, AdtCtorField<'db>>,
}

obj_pointee!(AdtCtor<'db>);

#[derive(Debug, Clone, SalsaValue)]
pub enum AdtCtorSyntax<'db> {
    Unit,
    Tuple,
    Named(
        #[salsa_value(unsafe(prove(Symbol<'db>: SalsaValue)))]
        FastHashMap<Symbol<'db>, AdtCtorFieldIdx>,
    ),
}

impl<'db> AdtCtorSyntax<'db> {
    pub fn style(&self) -> AdtCtorSyntaxStyle {
        match self {
            AdtCtorSyntax::Unit => AdtCtorSyntaxStyle::Unit,
            AdtCtorSyntax::Tuple => AdtCtorSyntaxStyle::Tuple,
            AdtCtorSyntax::Named(_) => AdtCtorSyntaxStyle::Named,
        }
    }

    pub fn unwrap_names(&self) -> &FastHashMap<Symbol<'db>, AdtCtorFieldIdx> {
        match self {
            AdtCtorSyntax::Named(v) => v,
            _ => unreachable!(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AdtCtorSyntaxStyle {
    Unit,
    Tuple,
    Named,
}

impl AdtCtorSyntaxStyle {
    pub fn is_unit(&self) -> bool {
        matches!(self, AdtCtorSyntaxStyle::Unit)
    }

    pub fn is_tuple(&self) -> bool {
        matches!(self, AdtCtorSyntaxStyle::Tuple)
    }

    pub fn is_named(&self) -> bool {
        matches!(self, AdtCtorSyntaxStyle::Named)
    }

    pub fn style_name<'db>(self, db: &'db Session) -> Symbol<'db> {
        match self {
            AdtCtorSyntaxStyle::Unit => symbol!(db, "unit-style"),
            AdtCtorSyntaxStyle::Tuple => symbol!(db, "tuple-style"),
            AdtCtorSyntaxStyle::Named => symbol!(db, "braced"),
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AdtCtorField<'db> {
    pub span: Span<'db>,
    pub idx: AdtCtorFieldIdx,
    pub vis: Visibility<'db>,
    pub ident: Option<Ident<'db>>,
    pub ty: LateInit<SigTy<'db>>,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct AdtCtorInstance<'db> {
    pub def: Obj<'db, AdtCtor<'db>>,
    pub params: TyOrReList<'db>,
}

impl<'db> AdtCtorInstance<'db> {
    pub fn to_adt_instance(self, db: &'db Session) -> AdtInstance<'db> {
        AdtInstance {
            def: self.def.r(db).owner.item(db),
            params: self.params,
        }
    }

    pub fn to_adt_instance_ty(self, db: &'db Session) -> Ty<'db> {
        TyKind::Adt(self.to_adt_instance(db)).intern(db)
    }
}

// === Type Aliases === //

#[derive(Debug, Clone, SalsaValue)]
pub struct TypeAliasItem<'db> {
    /// The item defining this trait.
    pub item: Obj<'db, Item<'db>>,

    /// The set of parameter generics and associated types defined by this type alias.
    pub generics: Obj<'db, GenericBinder<'db>>,

    /// The body to which the type is expanded.
    pub body: LateInit<SigTy<'db>>,
}

obj_pointee!(TypeAliasItem<'db>);

// === Traits === //

#[derive(Debug, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TraitItem<'db> {
    /// The item defining this trait.
    pub item: Obj<'db, Item<'db>>,

    /// The set of parameter generics and associated types defined by this trait. This list starts
    /// with a `regular_generic_count` number of generic parameters followed by associated types.
    pub generics: LateInit<Obj<'db, GenericBinder<'db>>>,

    /// The set of traits inherited by the current trait.
    pub inherits: LateInit<SigTraitClauseList<'db>>,

    /// The number of generic parameters taken by this trait.
    pub regular_generic_count: LateInit<u32>,

    /// Maps associated type names to their generic parameter as bound in `generics`.
    #[salsa_value(unsafe(prove(
        Symbol<'db>: SalsaValue,
        Obj<'db, TypeGeneric<'db>>: SalsaValue,
    )))]
    pub associated_types: LateInit<FastHashMap<Symbol<'db>, Obj<'db, TypeGeneric<'db>>>>,

    /// The set of methods defined by this trait.
    pub methods: LateInit<Vec<Obj<'db, FnDef<'db>>>>,

    /// A map from method names to index.
    #[salsa_value(unsafe(prove(Symbol<'db>: SalsaValue)))]
    pub name_to_method: LateInit<FastHashMap<Symbol<'db>, u32>>,
}

obj_pointee!(TraitItem<'db>);

#[derive(Debug, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct ImplItem<'db> {
    pub item: Obj<'db, Item<'db>>,
    pub generics: Obj<'db, GenericBinder<'db>>,
    pub trait_: LateInit<Option<SigTraitInstance<'db>>>,
    pub target: LateInit<SigTy<'db>>,
    pub methods: LateInit<Vec<Option<Obj<'db, FnDef<'db>>>>>,
}

obj_pointee!(ImplItem<'db>);

// === Generics === //

/// A container for a list of generics which can be substituted all at once.
#[derive(Debug, Clone, Hash, Eq, PartialEq, Default, SalsaValue)]
pub struct GenericBinder<'db> {
    pub defs: Vec<AnyGeneric<'db>>,
}

obj_pointee!(GenericBinder<'db>);

impl<'db> GenericBinder<'db> {
    pub fn seal(self, builder: &ObjBuilder<'db>) -> Obj<'db, GenericBinder<'db>> {
        let db = builder.db();
        let binder = self.alloc_obj(builder);

        for (i, generic) in binder.r(db).defs.iter().enumerate() {
            LateInit::init(
                db,
                match generic {
                    AnyGeneric::Re(generic) => &generic.r(db).binder,
                    AnyGeneric::Ty(generic) => &generic.r(db).binder,
                },
                PosInBinder {
                    def: binder,
                    idx: i as u32,
                },
            );
        }

        binder
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AnyGeneric<'db> {
    Re(Obj<'db, RegionGeneric<'db>>),
    Ty(Obj<'db, TypeGeneric<'db>>),
}

impl<'db> AnyGeneric<'db> {
    pub fn kind(self) -> TyOrReKind {
        match self {
            AnyGeneric::Re(_) => TyOrReKind::Re,
            AnyGeneric::Ty(_) => TyOrReKind::Ty,
        }
    }

    pub fn ident(self, s: &'db Session) -> AnyGenericIdent<'db> {
        match self {
            AnyGeneric::Re(def) => AnyGenericIdent::Re(def.r(s).lifetime),
            AnyGeneric::Ty(def) => AnyGenericIdent::Ty(def.r(s).ident),
        }
    }

    pub fn as_re(self) -> Option<Obj<'db, RegionGeneric<'db>>> {
        match self {
            AnyGeneric::Re(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_ty(self) -> Option<Obj<'db, TypeGeneric<'db>>> {
        match self {
            AnyGeneric::Ty(v) => Some(v),
            _ => None,
        }
    }

    pub fn unwrap_re(self) -> Obj<'db, RegionGeneric<'db>> {
        self.as_re().unwrap()
    }

    pub fn unwrap_ty(self) -> Obj<'db, TypeGeneric<'db>> {
        self.as_ty().unwrap()
    }

    pub fn binder(self, db: &'db Session) -> PosInBinder<'db> {
        match self {
            AnyGeneric::Re(re) => *re.r(db).binder,
            AnyGeneric::Ty(ty) => *ty.r(db).binder,
        }
    }

    pub fn clauses(self, db: &'db Session) -> SigTraitClauseList<'db> {
        match self {
            AnyGeneric::Re(re) => *re.r(db).clauses,
            AnyGeneric::Ty(ty) => *ty.r(db).clauses,
        }
    }

    pub fn span(self, db: &'db Session) -> Span<'db> {
        match self {
            AnyGeneric::Re(v) => v.r(db).span.inner(),
            AnyGeneric::Ty(v) => v.r(db).span.inner(),
        }
    }
}

#[derive_where(Debug)]
#[derive(Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct RegionGeneric<'db> {
    #[derive_where(skip)]
    pub span: SpanHashable<'db>,
    pub lifetime: Lifetime<'db>,
    #[derive_where(skip)]
    pub binder: LateInit<PosInBinder<'db>>,
    pub clauses: LateInit<SigTraitClauseList<'db>>,
}

obj_pointee!(RegionGeneric<'db>);

#[derive_where(Debug)]
#[derive(Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TypeGeneric<'db> {
    #[derive_where(skip)]
    pub span: SpanHashable<'db>,
    pub ident: Ident<'db>,
    #[derive_where(skip)]
    pub binder: LateInit<PosInBinder<'db>>,
    pub clauses: LateInit<SigTraitClauseList<'db>>,
}

obj_pointee!(TypeGeneric<'db>);

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct PosInBinder<'db> {
    pub def: Obj<'db, GenericBinder<'db>>,
    pub idx: u32,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum AnyGenericIdent<'db> {
    Re(Lifetime<'db>),
    Ty(Ident<'db>),
}

impl<'db> HasSpan<'db> for AnyGenericIdent<'db> {
    fn span(&self, db: &'db Session) -> Span<'db> {
        match self {
            AnyGenericIdent::Re(v) => v.span(db),
            AnyGenericIdent::Ty(v) => v.span(db),
        }
    }
}

impl<'db> AnyGenericIdent<'db> {
    pub fn text(self) -> Symbol<'db> {
        match self {
            AnyGenericIdent::Re(lifetime) => lifetime.name,
            AnyGenericIdent::Ty(ident) => ident.text,
        }
    }
}
