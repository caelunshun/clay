use crate::{
    base::{Span, Symbol},
    hir_builder::resolver::PathFmtOpts,
    symbol,
    syntax::{
        ast::Ident,
        defs::{AdtId, DefId, EnumId, StructId, TypeAliasId, Visibility},
        types::{AdtInstance, GenericBinder, SigTy, Ty, TyKind, TyOrReList},
    },
    utils::salsa::ValueInternExt as _,
};
use balsa::{LateInit, Obj, Session, split_query};
use clay_core::FastHashMap;
use index_vec::{IndexVec, define_index_type};
use salsa::Database;

// === AdtBody === //

split_query! {
    pub tracked[returns(copy)] fn adt_body(db: &dyn Database, id: AdtId) -> AdtBody;
}

impl AdtId {
    pub fn body(self, s: &Session) -> AdtBody {
        adt_body(s.db(), self)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AdtBody {
    Struct(Obj<AdtBodyStruct>),
    Enum(Obj<AdtBodyEnum>),
}

impl From<Obj<AdtBodyStruct>> for AdtBody {
    fn from(body: Obj<AdtBodyStruct>) -> Self {
        AdtBody::Struct(body)
    }
}

impl From<Obj<AdtBodyEnum>> for AdtBody {
    fn from(body: Obj<AdtBodyEnum>) -> Self {
        AdtBody::Enum(body)
    }
}

impl AdtBody {
    pub fn item(self, s: &Session) -> AdtId {
        match self {
            AdtBody::Struct(body) => body.r(s).item.as_adt(),
            AdtBody::Enum(body) => body.r(s).item.as_adt(),
        }
    }

    pub fn as_enum(self) -> Option<Obj<AdtBodyEnum>> {
        match self {
            AdtBody::Enum(def) => Some(def),
            AdtBody::Struct(_) => None,
        }
    }

    pub fn as_struct(self) -> Option<Obj<AdtBodyStruct>> {
        match self {
            AdtBody::Struct(def) => Some(def),
            AdtBody::Enum(_) => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct AdtBodyStruct {
    pub item: StructId,
    pub ctor: LateInit<Obj<AdtCtor>>,
}

balsa::obj_pointee!(AdtBodyStruct => [no_eq]);

#[derive(Debug, Clone)]
pub struct AdtBodyEnum {
    pub item: EnumId,
    pub variants: LateInit<IndexVec<AdtEnumVariantIdx, Obj<AdtEnumVariant>>>,
    pub by_name: LateInit<FastHashMap<Symbol, AdtEnumVariantIdx>>,
}

balsa::obj_pointee!(AdtBodyEnum => [no_eq]);

define_index_type! {
    pub struct AdtEnumVariantIdx = u32;
}

#[derive(Debug, Clone)]
pub struct AdtEnumVariant {
    pub body: Obj<AdtBodyEnum>,
    pub span: Span,
    pub idx: AdtEnumVariantIdx,
    pub ident: Ident,
    pub ctor: LateInit<Obj<AdtCtor>>,
}

balsa::obj_pointee!(AdtEnumVariant => [no_eq]);

impl AdtEnumVariant {
    pub fn item(&self, s: &Session) -> EnumId {
        self.body.r(s).item
    }
}

// === AdtCtor === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AdtCtorOwner {
    Struct(Obj<AdtBodyStruct>),
    EnumVariant(Obj<AdtEnumVariant>),
}

impl AdtCtorOwner {
    pub fn item(self, s: &Session) -> AdtId {
        self.body(s).item(s)
    }

    pub fn body(self, s: &Session) -> AdtBody {
        match self {
            AdtCtorOwner::Struct(def) => AdtBody::Struct(def),
            AdtCtorOwner::EnumVariant(def) => AdtBody::Enum(def.r(s).body),
        }
    }

    pub fn path(self, s: &Session, opts: PathFmtOpts<DefId>) -> String {
        match self {
            AdtCtorOwner::Struct(struct_) => struct_.r(s).item.path(s, opts),
            AdtCtorOwner::EnumVariant(variant) => {
                format!(
                    "{}::{}",
                    variant.r(s).item(s).path(s, opts),
                    variant.r(s).ident.text,
                )
            }
        }
    }

    pub fn bare_identified_what(self, s: &Session, opts: PathFmtOpts<DefId>) -> String {
        format!(
            "{} `{}`",
            match self {
                AdtCtorOwner::Struct(_) => "struct",
                AdtCtorOwner::EnumVariant(_) => "enum variant",
            },
            self.path(s, opts),
        )
    }

    pub fn bare_whats(self) -> Symbol {
        match self {
            AdtCtorOwner::Struct(..) => symbol!("`struct`s"),
            AdtCtorOwner::EnumVariant(..) => symbol!("`enum` variants"),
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
    pub vis: Visibility<DefId>,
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
            def: self.def.r(s).owner.body(s).item(s),
            params: self.params,
        }
    }

    pub fn to_adt_instance_ty(self, s: &Session) -> Ty {
        TyKind::Adt(self.to_adt_instance(s)).intern(s)
    }
}

// === TypeAliasBody === //

split_query! {
    pub tracked[returns(copy)] fn type_alias_body(
        db: &dyn Database,
        id: TypeAliasId,
    ) -> TypeAliasBody;
}

impl TypeAliasId {
    pub fn body(self, s: &Session) -> TypeAliasBody {
        type_alias_body(s.db(), self)
    }
}

#[derive(Debug, Copy, Clone)]
pub struct TypeAliasBody {
    /// The set of parameter generics and associated types defined by this type alias.
    pub generics: Obj<GenericBinder>,

    /// The body to which the type is expanded.
    pub body: SigTy,
}

balsa::obj_pointee!(TypeAliasBody => [no_eq]);
