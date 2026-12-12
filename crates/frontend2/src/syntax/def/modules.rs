use crate::{
    base::{Span, Symbol},
    build_hir::modules::{FrozenModuleResolver, ItemCategory, ItemPathFmt, PathResolver as _},
    syntax::{
        ast::Ident,
        def::Attribute,
        func::FnItem,
        types::{AdtEnumVariant, AdtItem, AdtKindEnum, ImplItem, TraitItem, TypeAliasItem},
    },
};
use balsa::{LateInit, Obj, Session, obj_pointee};
use clay_core::{FastHashSet, FastIndexMap};
use salsa::SalsaValue;

#[derive(Debug, Clone)]
pub struct Crate<'db> {
    pub name: Symbol<'db>,
    pub root: LateInit<Obj<'db, Item<'db>>>,
    pub prelude: LateInit<Obj<'db, Item<'db>>>,
    pub items: LateInit<Vec<Obj<'db, Item<'db>>>>,
}

obj_pointee!(Crate<'db>);

#[derive(Clone)]
pub struct Item<'db> {
    pub krate: Obj<'db, Crate<'db>>,
    pub direct_parent: Option<Obj<'db, Item<'db>>>,
    pub category: ItemCategory,
    pub name: Option<Ident<'db>>,
    pub path: Symbol<'db>,
    pub direct_uses: LateInit<FastIndexMap<Symbol<'db>, DirectUse<'db>>>,
    pub glob_uses: LateInit<Vec<GlobUse<'db>>>,
    pub traits_in_scope: LateInit<FastHashSet<Obj<'db, TraitItem<'db>>>>,
    pub attrs: LateInit<Vec<Obj<'db, Attribute<'db>>>>,
    pub kind: LateInit<ItemKind<'db>>,
}

obj_pointee!(Item<'db>);

impl<'db> Item<'db> {
    pub fn display_path(&self, db: &'db Session) -> ItemPathFmt<'db> {
        ItemPathFmt {
            session: db,
            prefix: self.krate.r(db).name,
            main_part: self.path,
        }
    }

    pub fn bare_category_path(&self, db: &'db Session) -> String {
        format!(
            "{} `{}`",
            self.category.bare_what(db),
            self.display_path(db)
        )
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum Visibility<'db> {
    Pub,
    PubIn(Obj<'db, Item<'db>>),
}

impl<'db> Visibility<'db> {
    pub fn is_visible_to(self, db: &'db Session, vis_ctxt: Obj<'db, Item<'db>>) -> bool {
        match self {
            Visibility::Pub => true,
            Visibility::PubIn(vis_in) => FrozenModuleResolver(db).is_descendant(vis_ctxt, vis_in),
        }
    }
}

#[derive(Debug, Clone)]
pub struct GlobUse<'db> {
    pub span: Span<'db>,
    pub visibility: Visibility<'db>,
    pub target: Obj<'db, Item<'db>>,
}

#[derive(Debug, Clone)]
pub struct DirectUse<'db> {
    pub visibility: Visibility<'db>,
    pub target: Obj<'db, Item<'db>>,
    pub is_direct_child: bool,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum ItemKind<'db> {
    Module(Obj<'db, ModuleItem<'db>>),
    Adt(Obj<'db, AdtItem<'db>>),
    EnumVariant(Obj<'db, EnumVariantItem<'db>>),
    Trait(Obj<'db, TraitItem<'db>>),
    Impl(Obj<'db, ImplItem<'db>>),
    Fn(Obj<'db, FnItem<'db>>),
    TypeAlias(Obj<'db, TypeAliasItem<'db>>),
}

impl<'db> ItemKind<'db> {
    pub fn as_module(self) -> Option<Obj<'db, ModuleItem<'db>>> {
        match self {
            ItemKind::Module(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_adt(self) -> Option<Obj<'db, AdtItem<'db>>> {
        match self {
            ItemKind::Adt(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_enum_variant(self) -> Option<Obj<'db, EnumVariantItem<'db>>> {
        match self {
            ItemKind::EnumVariant(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_trait(self) -> Option<Obj<'db, TraitItem<'db>>> {
        match self {
            ItemKind::Trait(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_impl(self) -> Option<Obj<'db, ImplItem<'db>>> {
        match self {
            ItemKind::Impl(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_func(self) -> Option<Obj<'db, FnItem<'db>>> {
        match self {
            ItemKind::Fn(v) => Some(v),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct EnumVariantItem<'db> {
    pub item: Obj<'db, Item<'db>>,
    pub owner: Obj<'db, Item<'db>>,
    pub idx: u32,
}

obj_pointee!(EnumVariantItem<'db>);

impl<'db> EnumVariantItem<'db> {
    pub fn adt(&self, db: &'db Session) -> Obj<'db, AdtItem<'db>> {
        self.owner.r(db).kind.as_adt().unwrap()
    }

    pub fn adt_as_enum(&self, db: &'db Session) -> Obj<'db, AdtKindEnum<'db>> {
        self.adt(db).r(db).kind.as_enum().unwrap()
    }

    pub fn adt_variant(&self, db: &'db Session) -> Obj<'db, AdtEnumVariant<'db>> {
        self.adt_as_enum(db).r(db).variants[self.idx as usize]
    }
}

#[derive(Debug, Clone)]
pub struct ModuleItem<'db> {
    pub item: Obj<'db, Item<'db>>,
}

obj_pointee!(ModuleItem<'db>);
