use crate::{
    base::{Span, Symbol},
    parse::token::Ident,
    semantic::{
        lower::modules::{FrozenModuleResolver, ItemCategory, ItemPathFmt, PathResolver as _},
        syntax::{
            AdtEnumVariant, AdtItem, AdtKindEnum, Attribute, FnItem, ImplItem, TraitItem,
            TypeAliasItem,
        },
    },
};
use balsa::{LateInit, Obj, Session};
use clay_core::{FastHashSet, FastIndexMap};
use derive_where::derive_where;
use salsa::SalsaValue;

#[derive(Debug, Clone)]
pub struct Crate {
    pub name: Symbol,
    pub root: LateInit<Obj<Item>>,
    pub prelude: LateInit<Obj<Item>>,
    pub items: LateInit<Vec<Obj<Item>>>,
}

balsa::obj_pointee!(Crate => [no_eq]);

#[derive_where(Debug)]
#[derive(Clone)]
pub struct Item {
    #[derive_where(skip)]
    pub krate: Obj<Crate>,
    #[derive_where(skip)]
    pub direct_parent: Option<Obj<Item>>,
    pub category: ItemCategory,
    pub name: Option<Ident>,
    pub path: Symbol,
    pub direct_uses: LateInit<FastIndexMap<Symbol, DirectUse>>,
    pub glob_uses: LateInit<Vec<GlobUse>>,
    pub traits_in_scope: LateInit<FastHashSet<Obj<TraitItem>>>,
    pub attrs: LateInit<Vec<Obj<Attribute>>>,
    pub kind: LateInit<ItemKind>,
}

balsa::obj_pointee!(Item => [no_eq]);

impl Item {
    pub fn display_path(&self, s: &Session) -> ItemPathFmt {
        ItemPathFmt {
            prefix: self.krate.r(s).name,
            main_part: self.path,
        }
    }

    pub fn bare_category_path(&self, s: &Session) -> String {
        format!("{} `{}`", self.category.bare_what(s), self.display_path(s))
    }
}

#[derive(Debug, Copy, Clone)]
pub enum Visibility {
    Pub,
    PubIn(Obj<Item>),
}

impl Visibility {
    pub fn is_visible_to(self, s: &Session, vis_ctxt: Obj<Item>) -> bool {
        match self {
            Visibility::Pub => true,
            Visibility::PubIn(vis_in) => FrozenModuleResolver(s).is_descendant(vis_ctxt, vis_in),
        }
    }
}

#[derive(Debug, Clone)]
pub struct GlobUse {
    pub span: Span,
    pub visibility: Visibility,
    pub target: Obj<Item>,
}

#[derive(Debug, Clone)]
pub struct DirectUse {
    pub visibility: Visibility,
    pub target: Obj<Item>,
    pub is_direct_child: bool,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum ItemKind {
    Module(Obj<ModuleItem>),
    Adt(Obj<AdtItem>),
    EnumVariant(Obj<EnumVariantItem>),
    Trait(Obj<TraitItem>),
    Impl(Obj<ImplItem>),
    Fn(Obj<FnItem>),
    TypeAlias(Obj<TypeAliasItem>),
}

impl ItemKind {
    pub fn as_module(self) -> Option<Obj<ModuleItem>> {
        match self {
            ItemKind::Module(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_adt(self) -> Option<Obj<AdtItem>> {
        match self {
            ItemKind::Adt(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_enum_variant(self) -> Option<Obj<EnumVariantItem>> {
        match self {
            ItemKind::EnumVariant(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_trait(self) -> Option<Obj<TraitItem>> {
        match self {
            ItemKind::Trait(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_impl(self) -> Option<Obj<ImplItem>> {
        match self {
            ItemKind::Impl(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_func(self) -> Option<Obj<FnItem>> {
        match self {
            ItemKind::Fn(v) => Some(v),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct EnumVariantItem {
    pub item: Obj<Item>,
    pub owner: Obj<Item>,
    pub idx: u32,
}

balsa::obj_pointee!(EnumVariantItem => [no_eq]);

impl EnumVariantItem {
    pub fn adt(&self, s: &Session) -> Obj<AdtItem> {
        self.owner.r(s).kind.as_adt().unwrap()
    }

    pub fn adt_as_enum(&self, s: &Session) -> Obj<AdtKindEnum> {
        self.adt(s).r(s).kind.as_enum().unwrap()
    }

    pub fn adt_variant(&self, s: &Session) -> Obj<AdtEnumVariant> {
        self.adt_as_enum(s).r(s).variants[self.idx as usize]
    }
}

#[derive(Debug, Clone)]
pub struct ModuleItem {
    pub item: Obj<Item>,
}

balsa::obj_pointee!(ModuleItem => [no_eq]);
