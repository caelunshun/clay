use crate::{
    base::{Span, Symbol},
    hir_builder::resolver::{BaseModuleTree as _, FrozenModuleTree},
    symbol,
    syntax::{
        func::{FnDef, FnItem},
        types::{RegionGeneric, SigTraitClauseList, TypeGeneric},
    },
    utils::format::{SimpleListFormatGlue, format_list_into},
};
use balsa::{LateInit, Obj, Session, split_query};
use clay_core::FastIndexMap;
use index_vec::{IndexVec, define_index_type};
use salsa::Database;
use std::fmt;

// === DefId === //

define_index_type! {
    pub struct BuilderDefId = u32;
}

impl BuilderDefId {
    pub const ROOT: Self = BuilderDefId { _raw: 0 };
    pub const PRELUDE: Self = BuilderDefId { _raw: 1 };
}

#[salsa::tracked(no_lifetime)]
pub struct CrateId {
    #[returns(copy)]
    pub name: Symbol,

    #[tracked]
    pub root: LateInit<DefId>,

    #[tracked]
    pub prelude: LateInit<DefId>,

    #[tracked]
    pub all_def_ids: LateInit<IndexVec<BuilderDefId, DefId>>,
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
                            DefIdDisamb::BlockScope => write!(f, "scope"),
                            DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot => unreachable!(),
                        })
                    }),
                SimpleListFormatGlue::TURBO_LIST,
            )
        })
    }
}

impl DefId {
    pub fn kind(self, s: &Session) -> DefKind {
        self.disamb(s.db()).kind()
    }

    pub fn typed(self, s: &Session) -> TypedDefId {
        TypedDefId::new(s, self)
    }

    pub fn ownership_path(self, s: &Session) -> String {
        // TODO
        _ = s;
        format!("{self:?}")
    }

    pub fn contextual_path(self, s: &Session, in_scope: DefId) -> String {
        // TODO
        _ = in_scope;
        self.ownership_path(s)
    }

    pub fn bare_category_path(self, s: &Session, in_scope: DefId) -> String {
        format!(
            "{} `{}`",
            self.kind(s).bare_what(),
            self.contextual_path(s, in_scope),
        )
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
    BlockScope,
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

    pub fn kind(self) -> DefKind {
        match self {
            DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot | DefIdDisamb::Module { .. } => {
                DefKind::Module
            }
            DefIdDisamb::Trait { .. } => DefKind::Trait,
            DefIdDisamb::Struct { .. } => DefKind::Struct,
            DefIdDisamb::Enum { .. } => DefKind::Enum,
            DefIdDisamb::EnumVariant { .. } => DefKind::EnumVariant,
            DefIdDisamb::Fn { .. } => DefKind::Fn,
            DefIdDisamb::TypeAlias { .. } => DefKind::TypeAlias,
            DefIdDisamb::Impl { .. } => DefKind::Impl,
            DefIdDisamb::BlockScope { .. } => DefKind::BlockScope,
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

// === DefKind === //

macro_rules! define_kinds {
    ($($name:ident),*$(,)?) => {
        #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
        pub enum DefKind {
            $($name),*
        }

        paste::paste! {
            impl DefId {$(
                pub fn [< as_ $name:snake>](self, s: &Session) -> Option<[<$name Id>]> {
                    self.typed(s).[< as_ $name:snake>]()
                }

                #[track_caller]
                pub fn [< expect_ $name:snake>](self, s: &Session) -> [<$name Id>] {
                    self.typed(s).[< expect_ $name:snake>]()
                }
            )*}

            #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
            pub enum TypedDefId {
                $($name([<$name Id>]),)*
            }

            $(
                impl From<[<$name Id>]> for TypedDefId {
                    fn from(value: [<$name Id>]) -> Self {
                        Self::$name(value)
                    }
                }
            )*

            impl TypedDefId {
                pub fn new(s: &Session, id: DefId) -> Self {
                    Self::from_parts(id.kind(s), id)
                }

                pub const fn from_parts(kind: DefKind, id: DefId) -> Self {
                    match kind {
                        $(DefKind::$name => Self::$name([<$name Id>]::new_unchecked(id)),)*
                    }
                }

                pub const fn raw(self) -> DefId {
                    match self {
                        $(Self::$name(v) => v.raw(),)*
                    }
                }

                pub const fn kind(self) -> DefKind {
                    match self {
                        $(Self::$name(_) => DefKind::$name,)*
                    }
                }

                $(
                    pub const fn [< as_ $name:snake>](self) -> Option<[<$name Id>]> {
                        match self {
                            Self::$name(v) => Some(v),
                            _ => None,
                        }
                    }

                    pub fn [< expect_ $name:snake>](self) -> [<$name Id>] {
                        self.[< as_ $name:snake>]().unwrap_or_else(|| {
                            panic!(
                                "{:?} is {}, not {}",
                                self.raw(),
                                self.kind().a_what(),
                                [<$name Id>]::KIND.a_what(),
                            )
                        })
                    }
                )*
            }

            $(
                #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, salsa::Supertype)]
                pub struct [<$name Id>](DefId);

                impl [<$name Id>] {
                    pub const KIND: DefKind = DefKind::$name;

                    pub fn new(s: &Session, id: DefId) -> Self {
                        let real_kind = id.kind(s);

                        if real_kind != Self::KIND {
                            panic!("{id:?} is {}, not {}", real_kind.a_what(), Self::KIND.a_what());
                        }

                        Self::new_unchecked(id)
                    }

                    pub fn try_new(s: &Session, id: DefId) -> Option<Self> {
                        let real_kind = id.kind(s);
                        (real_kind == Self::KIND).then_some(Self::new_unchecked(id))
                    }

                    pub const fn new_unchecked(id: DefId) -> Self {
                        Self(id)
                    }

                    pub const fn any_type(self) -> TypedDefId {
                        TypedDefId::$name(self)
                    }

                    pub const fn raw(self) -> DefId {
                        self.0
                    }
                }
            )*
        }
    };
}

define_kinds! {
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

impl DefKind {
    pub fn is_module(self) -> bool {
        matches!(self, DefKind::Module)
    }

    pub fn can_be_glob_imported(self) -> bool {
        matches!(self, DefKind::Module | DefKind::Enum)
    }

    pub fn bare_what(self) -> Symbol {
        match self {
            DefKind::Module => symbol!("module"),
            DefKind::Trait => symbol!("trait"),
            DefKind::Struct => symbol!("struct"),
            DefKind::Enum => symbol!("enum"),
            DefKind::EnumVariant => symbol!("enum variant"),
            DefKind::Fn => symbol!("function"),
            DefKind::TypeAlias => symbol!("type"),
            DefKind::Impl => symbol!("impl"),
            DefKind::BlockScope => symbol!("block scope"),
        }
    }

    pub fn a_what(self) -> Symbol {
        match self {
            DefKind::Module => symbol!("a module"),
            DefKind::Trait => symbol!("a trait"),
            DefKind::Struct => symbol!("a struct"),
            DefKind::Enum => symbol!("an enum"),
            DefKind::EnumVariant => symbol!("an enum variant"),
            DefKind::Fn => symbol!("a function"),
            DefKind::TypeAlias => symbol!("a type"),
            DefKind::Impl => symbol!("an impl"),
            DefKind::BlockScope => symbol!("a block scope"),
        }
    }
}

// === Categories === //

macro_rules! define_categories {
    ($(
        $(#[$attr:tt])*
        $name:ident $name_friendly:literal {
            $($variant:ident),*
            $(,)?
        }
    )*) => {
        paste::paste! {
            $(
                $(#[$($attr)*])*
                #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, salsa::Supertype)]
                pub enum $name {
                    $($variant([<$variant Id>]),)*
                }

                $(
                    impl From<[<$variant Id>]> for $name {
                        fn from(id: [<$variant Id>]) -> Self {
                            Self::$variant(id)
                        }
                    }
                )*

                impl $name {
                    pub const fn try_downcast(typed: TypedDefId) -> Option<Self> {
                        match typed {
                            $(TypedDefId::$variant(id) => Some(Self::$variant(id)),)*
                            _ => None,
                        }
                    }

                    pub fn downcast(typed: TypedDefId) -> Self {
                        Self::try_downcast(typed).unwrap_or_else(|| {
                            panic!(
                                "expected {}, got {} at {:?}",
                                $name_friendly,
                                typed.kind().bare_what(),
                                typed.raw()
                            )
                        })
                    }

                    pub const fn typed(self) -> TypedDefId {
                        match self {
                            $(Self::$variant(id) => TypedDefId::$variant(id),)*
                        }
                    }

                    pub const fn raw(self) -> DefId {
                        self.typed().raw()
                    }
                }
            )*
        }
    };
}

define_categories! {
    DefItemId "item" {
        Module,
        Trait,
        Struct,
        Enum,
        Fn,
        TypeAlias,
        Impl,
    }

    AdtId "ADT" {
        Struct,
        Enum,
    }
}

// === Queries === //

split_query! {
    pub fn fn_hir(db: &dyn Database, id: FnItem) -> Obj<FnDef>;

    pub fn ty_generic_clauses(db: &dyn Database, id: Obj<TypeGeneric>) -> SigTraitClauseList;
    pub fn re_generic_clauses(db: &dyn Database, id: Obj<RegionGeneric>) -> SigTraitClauseList;
}
