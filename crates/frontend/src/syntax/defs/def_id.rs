use crate::{
    base::{Span, Symbol},
    bool_enum,
    hir_builder::resolver::{BaseModuleTree, FrozenModuleTree, PathFmtMode},
    symbol,
    utils::mem::Handle,
};
use balsa::{LateInit, Session};
use clay_core::FastIndexMap;
use index_vec::{IndexVec, define_index_type};
use salsa::Database;
use std::fmt;
use thiserror::Error;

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
    pub info: CrateInfo,

    #[tracked]
    pub root: LateInit<DefId>,

    #[tracked]
    pub prelude: LateInit<DefId>,

    #[tracked]
    pub all_def_ids: LateInit<IndexVec<BuilderDefId, DefId>>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct CrateInfo {
    pub import_name: Symbol,
    pub is_local: CrateIsLocal,
}

bool_enum! {
    pub enum CrateIsLocal {
        true => Yes;
        false => No;
    }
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
///    - Regular salsa structs offer an advantage over a graph of `Obj`s from multiple owners since
///      we can attach metadata to these objects using salsa queries and offer multiple
///      implementations for queries using the split query mechanism, which is helpful for importing
///      definitions from both a local AST and a crate's compiled representation.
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
    #[returns(copy)]
    pub public_path_parent: Option<DefId>,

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
            f.write_str(&FrozenModuleTree(s).path(PathFmtMode::DEBUG_DISPLAY.to_opts(None), *self))
        })
    }
}

impl DefId {
    pub fn kind(self, s: &Session) -> DefKind {
        self.disamb(s.db()).kind()
    }

    pub fn as_typed(self, s: &Session) -> TypedDefId {
        TypedDefId::new(s, self)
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

// === Kinds === //

#[derive(Debug, Clone, Error)]
#[error("{:?} is {}, not {}", id.as_def_id(), id.kind().a_what(), expected)]
pub struct DefFromTypedError {
    pub id: TypedDefId,
    pub expected: &'static str,
}

pub trait DefIdUpcastTarget: Handle + salsa::AsId {
    fn upcast<T>(self) -> T
    where
        T: DefIdUpcastTarget,
        Self: DefIdUpcast<T>,
    {
        Self::perform_upcast(self)
    }
}

pub trait DefIdUpcast<T: DefIdUpcastTarget>: DefIdUpcastTarget {
    fn perform_upcast(me: Self) -> T;
}

pub trait DefIdWrapper: DefIdUpcastTarget {
    fn try_from_typed(id: TypedDefId) -> Result<Self, DefFromTypedError>;

    #[track_caller]
    fn expect_from_typed(id: TypedDefId) -> Self {
        Self::try_from_typed(id).unwrap()
    }

    fn try_new(s: &Session, id: DefId) -> Result<Self, DefFromTypedError> {
        Self::try_from_typed(TypedDefId::new(s, id))
    }

    #[track_caller]
    fn new(s: &Session, id: DefId) -> Self {
        Self::try_new(s, id).unwrap()
    }

    fn as_typed(self) -> TypedDefId;

    fn as_def_id(self) -> DefId;

    fn kind(self) -> DefKind;

    fn try_downcast<T: DefIdWrapper>(self) -> Result<T, DefFromTypedError> {
        T::try_from_typed(self.as_typed())
    }

    fn expect_downcast<T: DefIdWrapper>(self) -> T {
        T::expect_from_typed(self.as_typed())
    }
}

macro_rules! impl_wrapper_conversions {
    (
        ty = $ty_name:ident;
        snake_name = $snake_name:ident;
    ) => {
        paste::paste! {
            impl From<$ty_name> for DefId {
                fn from(value: $ty_name) -> Self {
                    value.as_def_id()
                }
            }

            impl From<$ty_name> for TypedDefId {
                fn from(value: $ty_name) -> Self {
                    value.as_typed()
                }
            }

            impl DefId {
                pub fn [< as_ $snake_name >](self, s: &Session) -> Result<$ty_name, DefFromTypedError> {
                    self.as_typed(s).[< as_ $snake_name>]()
                }

                #[track_caller]
                pub fn [< expect_ $snake_name >](self, s: &Session) -> $ty_name {
                    self.as_typed(s).[< expect_ $snake_name >]()
                }
            }

            impl TypedDefId {
                pub fn [< as_ $snake_name >](self) -> Result<$ty_name, DefFromTypedError> {
                    $ty_name::try_from_typed(self)
                }

                #[track_caller]
                pub fn [< expect_ $snake_name >](self) -> $ty_name {
                    self.[< as_ $snake_name >]().unwrap()
                }
            }

            impl DefIdUpcast<DefId> for $ty_name {
                fn perform_upcast(me: Self) -> DefId {
                    me.as_def_id()
                }
            }

            impl DefIdUpcast<$ty_name> for $ty_name {
                fn perform_upcast(me: Self) -> $ty_name {
                    me
                }
            }
        }
    };
}

macro_rules! define_kinds {
    ($($name:ident),*$(,)?) => {
        #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
        pub enum DefKind {
            $($name),*
        }

        paste::paste! {
            #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
            pub enum TypedDefId {
                $($name([<$name Id>]),)*
            }

            impl TypedDefId {
                pub fn from_parts(kind: DefKind, id: DefId) -> Self {
                    match kind {
                        $(DefKind::$name => Self::$name([<$name Id>]::new_unchecked(id)),)*
                    }
                }

                pub fn as_def_id(self) -> DefId {
                    match self {
                        $(Self::$name(v) => v.as_def_id(),)*
                    }
                }

                pub fn kind(self) -> DefKind {
                    match self {
                        $(Self::$name(_) => DefKind::$name,)*
                    }
                }
            }

            $(
                #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, salsa::Supertype)]
                pub struct [<$name Id>](DefId);

                impl [<$name Id>] {
                    pub const KIND: DefKind = DefKind::$name;

                    pub fn new_unchecked(id: DefId) -> Self {
                        Self(id)
                    }
                }

                impl DefIdUpcastTarget for [<$name Id>] {}

                impl DefIdWrapper for [<$name Id>] {
                    fn try_from_typed(id: TypedDefId) -> Result<Self, DefFromTypedError> {
                        match id {
                            TypedDefId::$name(id) => Ok(id),
                            _ => Err(DefFromTypedError {
                                id,
                                expected: stringify!($name),
                            }),
                        }
                    }

                    fn as_typed(self) -> TypedDefId {
                        TypedDefId::$name(self)
                    }

                    fn as_def_id(self) -> DefId {
                        self.0
                    }

                    fn kind(self) -> DefKind {
                        Self::KIND
                    }
                }

                impl_wrapper_conversions! {
                    ty = [<$name Id>];
                    snake_name = [<$name:snake>];
                }
            )*
        }
    };
}

define_kinds! {
    BlockScope,
    Enum,
    EnumVariant,
    Fn,
    Impl,
    Module,
    Struct,
    Trait,
    TypeAlias,
}

impl DefIdUpcastTarget for DefId {}

impl DefIdUpcast<DefId> for DefId {
    fn perform_upcast(me: Self) -> DefId {
        me
    }
}

impl DefId {
    pub fn try_cast<T: DefIdWrapper>(self, s: &Session) -> Result<T, DefFromTypedError> {
        T::try_from_typed(self.as_typed(s))
    }

    #[track_caller]
    pub fn expect_cast<T: DefIdWrapper>(self, s: &Session) -> T {
        self.try_cast(s).unwrap()
    }
}

impl TypedDefId {
    pub fn new(s: &Session, id: DefId) -> Self {
        Self::from_parts(id.kind(s), id)
    }

    pub fn try_cast<T: DefIdWrapper>(self) -> Result<T, DefFromTypedError> {
        T::try_from_typed(self)
    }

    #[track_caller]
    pub fn expect_cast<T: DefIdWrapper>(self) -> T {
        self.try_cast().unwrap()
    }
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
            DefKind::BlockScope => symbol!("block scope"),
            DefKind::Enum => symbol!("enum"),
            DefKind::EnumVariant => symbol!("enum variant"),
            DefKind::Fn => symbol!("function"),
            DefKind::Impl => symbol!("impl"),
            DefKind::Module => symbol!("module"),
            DefKind::Struct => symbol!("struct"),
            DefKind::Trait => symbol!("trait"),
            DefKind::TypeAlias => symbol!("type"),
        }
    }

    pub fn a_what(self) -> Symbol {
        match self {
            DefKind::BlockScope => symbol!("a block scope"),
            DefKind::Enum => symbol!("an enum"),
            DefKind::EnumVariant => symbol!("an enum variant"),
            DefKind::Fn => symbol!("a function"),
            DefKind::Impl => symbol!("an impl"),
            DefKind::Module => symbol!("a module"),
            DefKind::Struct => symbol!("a struct"),
            DefKind::Trait => symbol!("a trait"),
            DefKind::TypeAlias => symbol!("a type"),
        }
    }
}

// === Categories === //

macro_rules! define_upcasts {
    (
        $($lhs:ident => $rhs:ident),*
        $(,)?
    ) => {
        paste::paste! {$(
            impl From<[<$lhs Id>]> for [<$rhs Id>] {
                fn from(id: [<$lhs Id>]) -> Self {
                    Self::expect_from_typed(id.as_typed())
                }
            }

            impl DefIdUpcast<[<$rhs Id>]> for [<$lhs Id>] {
                fn perform_upcast(me: [<$lhs Id>]) -> [<$rhs Id>] {
                    [<$rhs Id>]::expect_from_typed(me.as_typed())
                }
            }

            impl [<$lhs Id>] {
                pub fn [< as_ $rhs:snake >](self) -> [< $rhs Id >] {
                    self.upcast()
                }
            }
        )*}
    };
}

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
                pub enum [<$name Id>] {
                    $($variant([<$variant Id>]),)*
                }

                impl DefIdUpcastTarget for [<$name Id>] {}

                impl DefIdWrapper for [<$name Id>] {
                    fn try_from_typed(id: TypedDefId) -> Result<Self, DefFromTypedError> {
                        match id {
                            $(TypedDefId::$variant(id) => Ok(Self::$variant(id)),)*
                            _ => Err(DefFromTypedError {
                                id,
                                expected: $name_friendly,
                            }),
                        }
                    }

                    fn as_typed(self) -> TypedDefId {
                        match self {
                            $(Self::$variant(id) => TypedDefId::$variant(id)),*
                        }
                    }

                    fn as_def_id(self) -> DefId {
                        self.as_typed().as_def_id()
                    }

                    fn kind(self) -> DefKind {
                        self.as_typed().kind()
                    }
                }

                define_upcasts! {
                    $($variant => $name),*
                }

                impl_wrapper_conversions! {
                    ty = [<$name Id>];
                    snake_name = [<$name:snake>];
                }
            )*
        }
    };
}

define_categories! {
    DefItem "item" {
        Enum,
        Fn,
        Impl,
        Module,
        Struct,
        Trait,
        TypeAlias,
    }

    Adt "ADT" {
        Enum,
        Struct,
    }

    GenericOwner "generic owner" {
        Enum,
        Fn,
        Impl,
        Struct,
        Trait,
        TypeAlias,
    }
}

define_upcasts! {
    Adt => GenericOwner
}
