use crate::base::{Span, Symbol};
use balsa::LateInit;
use clay_core::FastHashMap;
use salsa::Database;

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
    single_children: FastHashMap<Symbol, DefSingleChild<DefId>>,

    #[tracked]
    #[returns(deref)]
    glob_children: Vec<DefLink<DefId>>,
}

#[salsa::tracked]
impl DefId {
    #[salsa::tracked(returns(copy))]
    pub fn single_child(self, db: &dyn Database, name: Symbol) -> Option<DefSingleChild<DefId>> {
        self.single_children(db).get(&name).copied()
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub enum DefIdDisamb {
    Module {
        name: Symbol,
    },
    Trait {
        name: Symbol,
    },
    Struct {
        name: Symbol,
    },
    Enum {
        name: Symbol,
    },
    EnumVariant {
        name: Symbol,
    },
    Fn {
        name: Symbol,
    },
    TypeAlias {
        name: Symbol,
    },
    Impl {
        of_trait: Option<DefId>,
        for_adt: Option<DefId>,
    },
    BlockScope,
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

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct DefLink<R> {
    pub span: Span,
    pub target: R,
    pub visibility: Visibility<R>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum Visibility<R> {
    Pub,
    PubIn(R),
}
