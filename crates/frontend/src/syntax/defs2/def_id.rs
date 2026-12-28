use crate::{
    base::{Span, Symbol},
    bool_enum, format_lazy, symbol,
    syntax::{
        func::{FnDef, FnItem},
        types::{RegionGeneric, SigTraitClauseList, TypeGeneric},
    },
    utils::format::{ErasedFormat, SimpleListFormatGlue, format_list_into},
};
use balsa::{LateInit, Obj, Session, split_query};
use clay_core::FastIndexMap;
use index_vec::{IndexVec, define_index_type};
use salsa::{AsId, Database};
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
    #[returns(copy)]
    pub is_local: CrateIsLocal,

    #[tracked]
    pub root: LateInit<DefId>,

    #[tracked]
    pub prelude: LateInit<DefId>,

    #[tracked]
    pub all_def_ids: LateInit<IndexVec<BuilderDefId, DefId>>,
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
        Session::with_attached(|s| self.format_path(f, s, PathFmtOptions::DEBUG_DISPLAY))
    }
}

impl DefId {
    pub fn kind(self, s: &Session) -> DefKind {
        self.disamb(s.db()).kind()
    }

    pub fn typed(self, s: &Session) -> TypedDefId {
        TypedDefId::new(s, self)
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

// === Def Operations === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum DefAncestorChain {
    Canonical,
    PublicPath,
}

#[derive(Debug, Clone)]
pub struct DefAncestorIter<'sess> {
    session: &'sess Session,
    chain: DefAncestorChain,
    curr: Option<DefId>,
}

impl<'sess> DefAncestorIter<'sess> {
    pub fn new(s: &'sess Session, chain: DefAncestorChain, first: Option<DefId>) -> Self {
        Self {
            session: s,
            chain,
            curr: first,
        }
    }

    pub fn chain(&self) -> DefAncestorChain {
        self.chain
    }
}

impl Iterator for DefAncestorIter<'_> {
    type Item = DefId;

    fn next(&mut self) -> Option<Self::Item> {
        let s = self.session;
        let curr = self.curr?;

        self.curr = curr.parent_in_chain(s, self.chain);

        Some(curr)
    }
}

impl DefId {
    pub fn parent_in_chain(self, s: &Session, chain: DefAncestorChain) -> Option<DefId> {
        match chain {
            DefAncestorChain::Canonical => self.parent(s.db()),
            DefAncestorChain::PublicPath => self.public_path_parent(s.db()),
        }
    }

    pub fn ancestors<'sess>(self, s: &'sess Session) -> DefAncestorIter<'sess> {
        DefAncestorIter::new(s, DefAncestorChain::Canonical, Some(self))
    }

    pub fn public_path_ancestors<'sess>(self, s: &'sess Session) -> DefAncestorIter<'sess> {
        DefAncestorIter::new(s, DefAncestorChain::PublicPath, Some(self))
    }
}

#[salsa::tracked]
impl DefId {
    #[salsa::tracked(returns(copy))]
    pub fn single_child(self, db: &dyn Database, name: Symbol) -> Option<DefSingleChild<DefId>> {
        self.single_children(db).get(&name).copied()
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct PathFmtOptions {
    pub path_chain: DefAncestorChain,
    pub local_prefix_mode: LocalPathPrefixMode,
    pub foreign_prefix_mode: ForeignPathPrefixMode,
    pub shortcut_from_scope: Option<DefId>,
    pub verbose: bool,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum LocalPathPrefixMode {
    UseName,
    UseCrate,
    Omit,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum ForeignPathPrefixMode {
    UseLocalName,
}

impl PathFmtOptions {
    pub const CANONICAL_FOR_DIAG: PathFmtOptions = PathFmtOptions {
        path_chain: DefAncestorChain::Canonical,
        local_prefix_mode: LocalPathPrefixMode::UseCrate,
        foreign_prefix_mode: ForeignPathPrefixMode::UseLocalName,
        shortcut_from_scope: None,
        verbose: false,
    };

    pub const PUBLIC_FOR_DIAG: PathFmtOptions = PathFmtOptions {
        path_chain: DefAncestorChain::PublicPath,
        local_prefix_mode: LocalPathPrefixMode::UseCrate,
        foreign_prefix_mode: ForeignPathPrefixMode::UseLocalName,
        shortcut_from_scope: None,
        verbose: false,
    };

    pub const DEBUG_DISPLAY: PathFmtOptions = PathFmtOptions {
        path_chain: DefAncestorChain::Canonical,
        local_prefix_mode: LocalPathPrefixMode::UseCrate,
        foreign_prefix_mode: ForeignPathPrefixMode::UseLocalName,
        shortcut_from_scope: None,
        verbose: true,
    };

    #[must_use]
    pub const fn with_path_chain(mut self, mode: DefAncestorChain) -> Self {
        self.path_chain = mode;
        self
    }

    #[must_use]
    pub const fn with_local_prefix_mode(mut self, mode: LocalPathPrefixMode) -> Self {
        self.local_prefix_mode = mode;
        self
    }

    #[must_use]
    pub const fn with_foreign_prefix_mode(mut self, mode: ForeignPathPrefixMode) -> Self {
        self.foreign_prefix_mode = mode;
        self
    }

    #[must_use]
    pub const fn with_shortcut_from_scope(mut self, scope: Option<DefId>) -> Self {
        self.shortcut_from_scope = scope;
        self
    }
}

impl DefId {
    pub fn path(self, s: &Session, opts: PathFmtOptions) -> impl fmt::Display {
        fmt::from_fn(move |f| self.format_path(f, s, opts))
    }

    pub fn format_path(
        self,
        f: &mut fmt::Formatter,
        s: &Session,
        opts: PathFmtOptions,
    ) -> fmt::Result {
        let PathFmtOptions {
            path_chain,
            local_prefix_mode,
            foreign_prefix_mode,
            shortcut_from_scope,
            verbose,
        } = opts;

        // if let Some(shortcut_from_scope) = shortcut_from_scope
        //     && let Some(resolved) = FrozenModuleTree(s)
        //         .discover_resolutions(shortcut_from_scope)
        //         .unique_prioritizing(|| {})
        // {
        //     todo!()
        // }

        let mut ancestor_fmt = DefAncestorIter::new(s, path_chain, Some(self))
            .filter(|part| {
                !matches!(
                    part.disamb(s.db()),
                    DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot
                )
            })
            .map(|part| {
                ErasedFormat::<[usize; 2]>::from_fn(move |f| {
                    match part.disamb(s.db()) {
                        DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot => unreachable!(),
                        DefIdDisamb::Module { name }
                        | DefIdDisamb::Trait { name }
                        | DefIdDisamb::Struct { name }
                        | DefIdDisamb::Enum { name }
                        | DefIdDisamb::EnumVariant { name }
                        | DefIdDisamb::Fn { name }
                        | DefIdDisamb::TypeAlias { name } => f.write_str(name.text(s.db()))?,
                        DefIdDisamb::Impl { .. } => f.write_str("{impl}")?,
                        DefIdDisamb::BlockScope => f.write_str("{scope}")?,
                    }

                    if verbose {
                        write!(f, "#{:?}", part.as_id())?;
                    }

                    Ok(())
                })
            })
            .collect::<Vec<_>>();

        ancestor_fmt.reverse();

        let krate = self.krate(s.db());
        let prefix = if krate.is_local(s.db()).is_truthy() {
            match local_prefix_mode {
                LocalPathPrefixMode::UseName => {
                    Some(format_lazy!(in [usize; 2]; "{}", krate.name(s.db())))
                }
                LocalPathPrefixMode::UseCrate => Some(format_lazy!("crate")),
                LocalPathPrefixMode::Omit => None,
            }
        } else {
            match foreign_prefix_mode {
                ForeignPathPrefixMode::UseLocalName => Some(format_lazy!("{}", krate.name(s.db()))),
            }
        };

        format_list_into(
            f,
            prefix.into_iter().chain(ancestor_fmt),
            SimpleListFormatGlue::TURBO_LIST,
        )?;

        Ok(())
    }
}

// === Def Queries === //

split_query! {
    pub fn fn_hir(db: &dyn Database, id: FnItem) -> Obj<FnDef>;

    pub fn ty_generic_clauses(db: &dyn Database, id: Obj<TypeGeneric>) -> SigTraitClauseList;
    pub fn re_generic_clauses(db: &dyn Database, id: Obj<RegionGeneric>) -> SigTraitClauseList;
}
