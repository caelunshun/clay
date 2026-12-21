use crate::{
    base::{Span, Symbol},
    hir_builder::resolver::{BaseModuleTree as _, FrozenModuleTree},
    symbol,
    utils::format::{SimpleListFormatGlue, format_list_into},
};
use balsa::{LateInit, Session};
use clay_core::FastIndexMap;
use salsa::Database;
use std::fmt;

#[salsa::tracked(no_lifetime)]
pub struct CrateId {
    #[returns(copy)]
    pub name: Symbol,

    #[tracked]
    pub root: LateInit<DefId>,

    #[tracked]
    pub prelude: LateInit<DefId>,

    #[tracked]
    pub all_def_ids: LateInit<Vec<DefId>>,
}

/// A `DefId` plays dual duty as...
///
/// - An object within the module resolution system, acting as...
///    - A module, duh.
///    - An item (e.g. an ADT definition, a trait definition, an enum variant, etc) which can be
///      referred to using a path.
///    - A scope (e.g. a block scope in a function), possibly with imports.
///    - Notably, `use` statements are not included, which is unlike what `rustc` does with its
///      `DefId`s! Instead, we model these as objects which introduce `single_children` and
///      `glob_children` to their parent `DefId` in much the same way a direct child would act.
/// - An ID to queries for incremental compilation...
///    - For example, even though you can't refer to an `impl` block or its contents directly, nor
///      can we attach `use` statements to it, we nonetheless consider it a `DefId` with child
///      `DefId`s for each of its function items.
///    - The rationale is that we already go through the effort of converting the AST into a graph
///      for module resolution and that graph turns out to be very useful for keying queries so why
///      not do both?
///
/// See [`DefIdDisamb`] for the set of things a `DefId` could represent. The specific user-data for
/// a given `DefId` is attached using `specify` and regular queries defined in the actual lowering
/// logic since we don't want to directly expose that inside the IR module.
#[salsa::tracked(no_lifetime)]
pub struct DefId {
    #[returns(copy)]
    pub krate: CrateId,

    #[returns(copy)]
    pub parent: Option<DefId>,

    #[returns(copy)]
    pub disamb: DefIdDisamb,

    #[tracked]
    pub span: LateInit<Span>,

    #[tracked]
    pub single_children: LateInit<FastIndexMap<Symbol, DefSingleChild<DefId>>>,

    #[tracked]
    pub glob_children: LateInit<Vec<DefLink<DefId>>>,
}

impl fmt::Debug for DefId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|s| {
            let mut ancestors = FrozenModuleTree(s).ancestors(*self);
            ancestors.reverse();

            format_list_into(
                f,
                ancestors
                    .iter()
                    .filter(|ancestor| {
                        !matches!(
                            ancestor.disamb(s.db()),
                            DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot
                        )
                    })
                    .map(|ancestor| {
                        fmt::from_fn(|f| match ancestor.disamb(s.db()) {
                            DefIdDisamb::Module { name }
                            | DefIdDisamb::Trait { name }
                            | DefIdDisamb::Struct { name }
                            | DefIdDisamb::Enum { name }
                            | DefIdDisamb::EnumVariant { name }
                            | DefIdDisamb::Fn { name }
                            | DefIdDisamb::TypeAlias { name } => write!(f, "{name}"),
                            DefIdDisamb::Impl { .. } => write!(f, "impl"),
                            DefIdDisamb::BlockScope { idx } => write!(f, "scope#{idx}"),
                            DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot => unreachable!(),
                        })
                    }),
                SimpleListFormatGlue::TURBO_LIST,
            )
        })
    }
}

#[salsa::tracked]
impl DefId {
    #[salsa::tracked(returns(copy))]
    pub fn single_child(self, db: &dyn Database, name: Symbol) -> Option<DefSingleChild<DefId>> {
        self.single_children(db).get(&name).copied()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum DefIdDisamb {
    ModuleRoot,
    PreludeRoot,
    Module { name: Symbol },
    Trait { name: Symbol },
    Struct { name: Symbol },
    Enum { name: Symbol },
    EnumVariant { name: Symbol },
    Fn { name: Symbol },
    TypeAlias { name: Symbol },
    Impl { of_trait: Symbol, for_adt: Symbol },
    BlockScope { idx: u32 },
}

impl DefIdDisamb {
    pub fn name(self) -> Option<Symbol> {
        match self {
            DefIdDisamb::Module { name }
            | DefIdDisamb::Trait { name }
            | DefIdDisamb::Struct { name }
            | DefIdDisamb::Enum { name }
            | DefIdDisamb::EnumVariant { name }
            | DefIdDisamb::Fn { name }
            | DefIdDisamb::TypeAlias { name } => Some(name),
            DefIdDisamb::ModuleRoot
            | DefIdDisamb::PreludeRoot
            | DefIdDisamb::Impl { .. }
            | DefIdDisamb::BlockScope { .. } => None,
        }
    }

    pub fn kind(self) -> DefIdKind {
        match self {
            DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot | DefIdDisamb::Module { .. } => {
                DefIdKind::Module
            }
            DefIdDisamb::Trait { .. } => DefIdKind::Trait,
            DefIdDisamb::Struct { .. } => DefIdKind::Struct,
            DefIdDisamb::Enum { .. } => DefIdKind::Enum,
            DefIdDisamb::EnumVariant { .. } => DefIdKind::EnumVariant,
            DefIdDisamb::Fn { .. } => DefIdKind::Fn,
            DefIdDisamb::TypeAlias { .. } => DefIdKind::TypeAlias,
            DefIdDisamb::Impl { .. } => DefIdKind::Impl,
            DefIdDisamb::BlockScope { .. } => DefIdKind::BlockScope,
        }
    }
}

#[derive(Debug, Copy, Clone)]
pub enum DefIdKind {
    Module,
    Trait,
    Struct,
    Enum,
    EnumVariant,
    Fn,
    TypeAlias,
    Impl,
    BlockScope,
}

impl DefIdKind {
    pub fn is_module(self) -> bool {
        matches!(self, DefIdKind::Module)
    }

    pub fn can_be_glob_imported(self) -> bool {
        matches!(self, DefIdKind::Module | DefIdKind::Enum)
    }

    pub fn bare_what(self) -> Symbol {
        match self {
            DefIdKind::Module => symbol!("module"),
            DefIdKind::Trait => symbol!("trait"),
            DefIdKind::Struct => symbol!("struct"),
            DefIdKind::Enum => symbol!("enum"),
            DefIdKind::EnumVariant => symbol!("enum variant"),
            DefIdKind::Fn => symbol!("function"),
            DefIdKind::TypeAlias => symbol!("type"),
            DefIdKind::Impl => symbol!("impl"),
            DefIdKind::BlockScope => symbol!("block scope"),
        }
    }

    pub fn a_what(self) -> Symbol {
        match self {
            DefIdKind::Module => symbol!("a module"),
            DefIdKind::Trait => symbol!("a trait"),
            DefIdKind::Struct => symbol!("a struct"),
            DefIdKind::Enum => symbol!("an enum"),
            DefIdKind::EnumVariant => symbol!("an enum variant"),
            DefIdKind::Fn => symbol!("a function"),
            DefIdKind::TypeAlias => symbol!("a type"),
            DefIdKind::Impl => symbol!("an impl"),
            DefIdKind::BlockScope => symbol!("a block scope"),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct DefSingleChild<R> {
    pub kind: DefSingleChildKind,
    pub link: DefLink<R>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum DefSingleChildKind {
    Owned,
    Use,
}

impl<R> DefSingleChild<R> {
    pub fn map_target<V>(self, f: impl FnMut(R) -> V) -> DefSingleChild<V> {
        DefSingleChild {
            kind: self.kind,
            link: self.link.map_target(f),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct DefLink<R> {
    pub span: Span,
    pub target: R,
    pub visibility: Visibility<R>,
}

impl<R> DefLink<R> {
    pub fn map_target<V>(self, mut f: impl FnMut(R) -> V) -> DefLink<V> {
        DefLink {
            span: self.span,
            target: f(self.target),
            visibility: self.visibility.map_target(f),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum Visibility<R> {
    Pub,
    PubIn(R),
}

impl<R> Visibility<R> {
    pub fn map_target<V>(self, f: impl FnOnce(R) -> V) -> Visibility<V> {
        match self {
            Visibility::Pub => Visibility::Pub,
            Visibility::PubIn(target) => Visibility::PubIn(f(target)),
        }
    }
}
