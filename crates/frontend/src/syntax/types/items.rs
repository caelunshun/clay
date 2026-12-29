use crate::{
    base::{HasSpan, Span, Symbol},
    semantic::lower::modules::ItemPathFmt,
    symbol,
    syntax::{
        ast::{Ident, Lifetime},
        defs::{Item, Visibility},
        defs2::GenericOwnerId,
        func::FnDef,
        types::{
            AdtInstance, SigTraitClauseList, SigTraitInstance, SigTy, Ty, TyKind, TyOrReKind,
            TyOrReList,
        },
    },
    utils::salsa::ValueInternExt as _,
};
use balsa::{LateInit, Obj, ObjBuilder, ObjPointee as _, Session, split_query};
use clay_core::FastHashMap;
use derive_where::derive_where;
use index_vec::{IndexVec, define_index_type};
use salsa::Database;
use std::fmt;

// === Adt Items === //

#[derive(Clone)]
pub struct AdtItem {
    pub item: Obj<Item>,
    pub generics: Obj<GenericBinder>,
    pub kind: LateInit<AdtKind>,
}

balsa::obj_pointee!(AdtItem => [no_eq]);

impl fmt::Debug for AdtItem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|s| {
            f.debug_tuple("AdtItem")
                .field(&self.item.r(s).path)
                .finish()
        })
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AdtKind {
    Struct(Obj<AdtKindStruct>),
    Enum(Obj<AdtKindEnum>),
}

impl AdtKind {
    pub fn as_enum(self) -> Option<Obj<AdtKindEnum>> {
        match self {
            AdtKind::Enum(def) => Some(def),
            AdtKind::Struct(_) => None,
        }
    }

    pub fn as_struct(self) -> Option<Obj<AdtKindStruct>> {
        match self {
            AdtKind::Struct(def) => Some(def),
            AdtKind::Enum(_) => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct AdtKindStruct {
    pub adt: Obj<AdtItem>,
    pub ctor: LateInit<Obj<AdtCtor>>,
}

balsa::obj_pointee!(AdtKindStruct => [no_eq]);

#[derive(Debug, Clone)]
pub struct AdtKindEnum {
    pub adt: Obj<AdtItem>,
    pub variants: LateInit<IndexVec<AdtEnumVariantIdx, Obj<AdtEnumVariant>>>,
    pub by_name: LateInit<FastHashMap<Symbol, AdtEnumVariantIdx>>,
}

balsa::obj_pointee!(AdtKindEnum => [no_eq]);

define_index_type! {
    pub struct AdtEnumVariantIdx = u32;
}

#[derive(Debug, Clone)]
pub struct AdtEnumVariant {
    pub owner: Obj<AdtKindEnum>,
    pub span: Span,
    pub idx: AdtEnumVariantIdx,
    pub ident: Ident,
    pub ctor: LateInit<Obj<AdtCtor>>,
}

balsa::obj_pointee!(AdtEnumVariant => [no_eq]);

// === Adt Constructor === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AdtCtorOwner {
    Struct(Obj<AdtKindStruct>),
    EnumVariant(Obj<AdtEnumVariant>),
}

impl AdtCtorOwner {
    pub fn bare_identified_what(self, s: &Session) -> String {
        match self {
            AdtCtorOwner::Struct(struct_) => {
                format!(
                    "struct `{}`",
                    struct_.r(s).adt.r(s).item.r(s).display_path(s),
                )
            }
            AdtCtorOwner::EnumVariant(variant) => format!(
                "enum variant `{}::{}`",
                variant.r(s).owner.r(s).adt.r(s).item.r(s).display_path(s),
                variant.r(s).ident.text,
            ),
        }
    }

    pub fn bare_whats(self) -> Symbol {
        match self {
            AdtCtorOwner::Struct(..) => symbol!("`struct`s"),
            AdtCtorOwner::EnumVariant(..) => symbol!("`enum` variants"),
        }
    }

    pub fn path(&self, s: &Session) -> ItemPathFmt {
        self.item(s).r(s).item.r(s).display_path(s)
    }

    pub fn item(self, s: &Session) -> Obj<AdtItem> {
        match self {
            AdtCtorOwner::Struct(def) => def.r(s).adt,
            AdtCtorOwner::EnumVariant(def) => def.r(s).owner.r(s).adt,
        }
    }
}

define_index_type! {
    pub struct AdtCtorFieldIdx = u32;
}

#[derive(Debug, Clone)]
pub struct AdtCtor {
    pub owner: AdtCtorOwner,
    pub syntax: AdtCtorSyntax,
    pub fields: IndexVec<AdtCtorFieldIdx, AdtCtorField>,
}

balsa::obj_pointee!(AdtCtor => [no_eq]);

#[derive(Debug, Clone)]
pub enum AdtCtorSyntax {
    Unit,
    Tuple,
    Named(FastHashMap<Symbol, AdtCtorFieldIdx>),
}

impl AdtCtorSyntax {
    pub fn style(&self) -> AdtCtorSyntaxStyle {
        match self {
            AdtCtorSyntax::Unit => AdtCtorSyntaxStyle::Unit,
            AdtCtorSyntax::Tuple => AdtCtorSyntaxStyle::Tuple,
            AdtCtorSyntax::Named(_) => AdtCtorSyntaxStyle::Named,
        }
    }

    pub fn unwrap_names(&self) -> &FastHashMap<Symbol, AdtCtorFieldIdx> {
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

    pub fn style_name(self) -> Symbol {
        match self {
            AdtCtorSyntaxStyle::Unit => symbol!("unit-style"),
            AdtCtorSyntaxStyle::Tuple => symbol!("tuple-style"),
            AdtCtorSyntaxStyle::Named => symbol!("braced"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct AdtCtorField {
    pub span: Span,
    pub idx: AdtCtorFieldIdx,
    pub vis: Visibility,
    pub ident: Option<Ident>,
    pub ty: LateInit<SigTy>,
}

#[derive(Debug, Copy, Clone)]
pub struct AdtCtorInstance {
    pub def: Obj<AdtCtor>,
    pub params: TyOrReList,
}

impl AdtCtorInstance {
    pub fn to_adt_instance(self, s: &Session) -> AdtInstance {
        AdtInstance {
            def: self.def.r(s).owner.item(s),
            params: self.params,
        }
    }

    pub fn to_adt_instance_ty(self, s: &Session) -> Ty {
        TyKind::Adt(self.to_adt_instance(s)).intern(s)
    }
}

// === Type Aliases === //

#[derive(Debug, Clone)]
pub struct TypeAliasItem {
    /// The item defining this trait.
    pub item: Obj<Item>,

    /// The set of parameter generics and associated types defined by this type alias.
    pub generics: Obj<GenericBinder>,

    /// The body to which the type is expanded.
    pub body: LateInit<SigTy>,
}

balsa::obj_pointee!(TypeAliasItem => [no_eq]);

// === Traits === //

#[derive(Debug, Clone)]
pub struct TraitItem {
    /// The item defining this trait.
    pub item: Obj<Item>,

    /// The set of parameter generics and associated types defined by this trait. This list starts
    /// with a `regular_generic_count` number of generic parameters followed by associated types.
    pub generics: LateInit<Obj<GenericBinder>>,

    /// The set of traits inherited by the current trait.
    pub inherits: LateInit<SigTraitClauseList>,

    /// The number of generic parameters taken by this trait.
    pub regular_generic_count: LateInit<u32>,

    /// Maps associated type names to their generic parameter as bound in `generics`.
    pub associated_types: LateInit<FastHashMap<Symbol, Obj<TypeGeneric>>>,

    /// The set of methods defined by this trait.
    pub methods: LateInit<Vec<Obj<FnDef>>>,

    /// A map from method names to index.
    pub name_to_method: LateInit<FastHashMap<Symbol, u32>>,
}

balsa::obj_pointee!(TraitItem => [no_eq]);

#[derive(Debug, Clone)]
pub struct ImplItem {
    pub item: Obj<Item>,
    pub generics: Obj<GenericBinder>,
    pub trait_: LateInit<Option<SigTraitInstance>>,
    pub target: LateInit<SigTy>,
    pub methods: LateInit<Vec<Option<Obj<FnDef>>>>,
}

balsa::obj_pointee!(ImplItem => [no_eq]);

// === Generics === //

/// A container for a list of generics which can be substituted all at once.
#[derive(Debug, Clone, Default)]
pub struct GenericBinder {
    pub defs: Vec<AnyGeneric>,
}

balsa::obj_pointee!(GenericBinder => [no_eq]);

impl GenericBinder {
    pub fn seal(self, builder: &ObjBuilder<'_>) -> Obj<GenericBinder> {
        let s = builder.session();
        let binder = self.alloc_obj(builder);

        for (i, generic) in binder.r(s).defs.iter().enumerate() {
            LateInit::init(
                match generic {
                    AnyGeneric::Re(generic) => &generic.r(s).binder,
                    AnyGeneric::Ty(generic) => &generic.r(s).binder,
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

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AnyGeneric {
    Re(Obj<RegionGeneric>),
    Ty(Obj<TypeGeneric>),
}

impl AnyGeneric {
    pub fn kind(self) -> TyOrReKind {
        match self {
            AnyGeneric::Re(_) => TyOrReKind::Re,
            AnyGeneric::Ty(_) => TyOrReKind::Ty,
        }
    }

    pub fn ident(self, s: &Session) -> AnyGenericIdent {
        match self {
            AnyGeneric::Re(def) => AnyGenericIdent::Re(def.r(s).lifetime),
            AnyGeneric::Ty(def) => AnyGenericIdent::Ty(def.r(s).ident),
        }
    }

    pub fn as_re(self) -> Option<Obj<RegionGeneric>> {
        match self {
            AnyGeneric::Re(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_ty(self) -> Option<Obj<TypeGeneric>> {
        match self {
            AnyGeneric::Ty(v) => Some(v),
            _ => None,
        }
    }

    pub fn unwrap_re(self) -> Obj<RegionGeneric> {
        self.as_re().unwrap()
    }

    pub fn unwrap_ty(self) -> Obj<TypeGeneric> {
        self.as_ty().unwrap()
    }

    pub fn binder(self, s: &Session) -> PosInBinder {
        match self {
            AnyGeneric::Re(re) => *re.r(s).binder,
            AnyGeneric::Ty(ty) => *ty.r(s).binder,
        }
    }

    pub fn clauses(self, s: &Session) -> SigTraitClauseList {
        match self {
            AnyGeneric::Re(re) => re.r(s).clauses.r(s),
            AnyGeneric::Ty(ty) => ty.r(s).clauses.r(s),
        }
    }

    pub fn span(self, s: &Session) -> Span {
        match self {
            AnyGeneric::Re(v) => v.r(s).span,
            AnyGeneric::Ty(v) => v.r(s).span,
        }
    }
}

#[derive_where(Debug)]
#[derive(Clone)]
pub struct RegionGeneric {
    #[derive_where(skip)]
    pub span: Span,
    pub lifetime: Lifetime,
    #[derive_where(skip)]
    pub binder: LateInit<PosInBinder>,
    pub clauses: GenericClauseHolder,
}

balsa::obj_pointee!(RegionGeneric => [no_eq]);

#[derive_where(Debug)]
#[derive(Clone)]
pub struct TypeGeneric {
    #[derive_where(skip)]
    pub span: Span,
    pub ident: Ident,
    #[derive_where(skip)]
    pub binder: LateInit<PosInBinder>,
    pub clauses: GenericClauseHolder,
}

balsa::obj_pointee!(TypeGeneric => [no_eq]);

#[salsa::tracked(debug, no_lifetime)]
pub struct GenericClauseHolder {}

split_query! {
    pub tracked[returns(copy), specify] fn resolve_generic_clause_holder(
        db: &dyn Database,
        holder: GenericClauseHolder,
    ) -> SigTraitClauseList;
}

impl GenericClauseHolder {
    pub fn r(self, s: &Session) -> SigTraitClauseList {
        resolve_generic_clause_holder(s.db(), self)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct PosInBinder {
    pub def: Obj<GenericBinder>,
    pub idx: u32,
}

#[derive(Debug, Copy, Clone)]
pub enum AnyGenericIdent {
    Re(Lifetime),
    Ty(Ident),
}

impl HasSpan for AnyGenericIdent {
    fn span(&self) -> Span {
        match self {
            AnyGenericIdent::Re(v) => v.span,
            AnyGenericIdent::Ty(v) => v.span,
        }
    }
}

impl AnyGenericIdent {
    pub fn text(self) -> Symbol {
        match self {
            AnyGenericIdent::Re(lifetime) => lifetime.name,
            AnyGenericIdent::Ty(ident) => ident.text,
        }
    }
}
