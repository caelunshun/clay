use self::fsm::{ResolveFsmAction, ResolveFsmError, ResolveFsmState};
use crate::{
    base::{ErrorGuaranteed, HardDiag, HasSpan, LeafDiag, Span, Symbol},
    format_lazy,
    syntax::{
        ast::{AstBarePath, AstPathPart},
        defs::{CrateInfo, DefIdDisamb, DefKind, DefLink, DefSingleChild, Visibility},
    },
    utils::{
        format::{ErasedFormat, SimpleListFormatGlue, format_list_into},
        iter::{CxIterator, CxIteratorNever},
        mem::Handle,
    },
};
use clay_core::FastHashSet;
use derive_where::derive_where;
use std::{fmt, marker::PhantomData};

// === Traits === //

pub trait BaseModuleTree: Sized {
    type Def: Handle;

    fn disamb(&self, def: Self::Def) -> DefIdDisamb;

    fn direct_parent(&self, def: Self::Def) -> Option<Self::Def>;

    fn krate_root(&self, def: Self::Def) -> Self::Def;

    fn prelude_root(&self, def: Self::Def) -> Self::Def;

    fn krate_info_for_printing(&self, def: Self::Def) -> CrateInfo;

    fn parent_for_printing(
        &self,
        def: Self::Def,
        chain: PreferredPathFormatChain,
    ) -> Option<Self::Def>;

    fn verbose_suffix_for_printing(
        &self,
        f: &mut fmt::Formatter<'_>,
        def: Self::Def,
    ) -> fmt::Result;

    fn as_path_tree_for_printing(&mut self) -> Option<&mut impl PathModuleTree<Def = Self::Def>>;

    fn kind(&self, def: Self::Def) -> DefKind {
        self.disamb(def).kind()
    }

    fn is_descendant_of(&self, ancestor: Self::Def, mut descendant: Self::Def) -> bool {
        loop {
            if ancestor == descendant {
                return true;
            }

            let Some(parent) = self.direct_parent(descendant) else {
                return false;
            };

            descendant = parent;
        }
    }

    fn normalize_to_module(&self, mut def: Self::Def) -> Self::Def {
        while !self.kind(def).is_module() {
            def = self.direct_parent(def).unwrap();
        }

        def
    }

    fn module_parent(&self, def: Self::Def) -> Option<Self::Def> {
        let def = self.normalize_to_module(def);
        self.direct_parent(def)
    }

    fn is_visible(&self, start: Self::Def, visibility: Visibility<Self::Def>) -> bool {
        match visibility {
            Visibility::Pub => true,
            Visibility::PubIn(target) => self.is_descendant_of(target, start),
        }
    }

    fn bare_what_path(&mut self, opts: PathFmtOpts<Self::Def>, target: Self::Def) -> String {
        format!(
            "{} `{}`",
            self.kind(target).bare_what(),
            self.path(opts, target)
        )
    }

    fn a_what_path(&mut self, opts: PathFmtOpts<Self::Def>, target: Self::Def) -> String {
        format!(
            "{} `{}`",
            self.kind(target).a_what(),
            self.path(opts, target)
        )
    }

    fn path_into(
        &mut self,
        f: &mut (impl ?Sized + fmt::Write),
        opts: PathFmtOpts<Self::Def>,
        target: Self::Def,
    ) -> fmt::Result {
        format_item_path_into(self, f, opts, target)
    }

    fn path(&mut self, opts: PathFmtOpts<Self::Def>, target: Self::Def) -> String {
        let mut accum = String::new();
        format_item_path_into(self, &mut accum, opts, target).unwrap();
        accum
    }
}

pub trait VisibilityModuleTree: BaseModuleTree {
    fn direct_module_child(&mut self, def: Self::Def, name: Symbol) -> Option<Self::Def>;

    fn resolve_visibility(
        &mut self,
        start: Self::Def,
        path: impl IntoIterator<Item = AstPathPart>,
    ) -> Result<Self::Def, ResolverError<Self::Def>> {
        VisibilityResolverState::new(start).step(self, path)
    }
}

pub trait PathModuleTree: BaseModuleTree {
    fn single_child(&mut self, def: Self::Def, name: Symbol) -> Option<DefSingleChild<Self::Def>>;

    fn single_children(
        &mut self,
        def: Self::Def,
    ) -> impl CxIterator<Self, Item = (Symbol, DefSingleChild<Self::Def>)> + use<Self>;

    fn glob_children(
        &mut self,
        def: Self::Def,
    ) -> impl CxIterator<Self, Item = DefLink<Self::Def>> + use<Self>;

    fn resolve_path(
        &mut self,
        start: Self::Def,
        path: impl IntoIterator<Item = AstPathPart>,
    ) -> Result<Self::Def, ResolverError<Self::Def>> {
        PathResolver::new(start).step(self, path)
    }

    fn resolve_bare_path(
        &mut self,
        start: Self::Def,
        path: &AstBarePath,
    ) -> Result<Self::Def, ErrorGuaranteed> {
        self.resolve_path(start, path.parts.iter().copied())
            .map_err(|err| err.to_diag(self).emit())
    }
}

#[derive_where(Copy, Clone)]
pub struct NeverModuleTree<T>(!, PhantomData<fn() -> T>);

impl<T: Handle> BaseModuleTree for NeverModuleTree<T> {
    type Def = T;

    fn disamb(&self, _def: Self::Def) -> DefIdDisamb {
        self.0
    }

    fn direct_parent(&self, _def: Self::Def) -> Option<Self::Def> {
        self.0
    }

    fn krate_root(&self, _def: Self::Def) -> Self::Def {
        self.0
    }

    fn prelude_root(&self, _def: Self::Def) -> Self::Def {
        self.0
    }

    fn krate_info_for_printing(&self, _def: Self::Def) -> CrateInfo {
        self.0
    }

    fn parent_for_printing(
        &self,
        _def: Self::Def,
        _chain: PreferredPathFormatChain,
    ) -> Option<Self::Def> {
        self.0
    }

    fn verbose_suffix_for_printing(
        &self,
        _f: &mut fmt::Formatter<'_>,
        _def: Self::Def,
    ) -> fmt::Result {
        self.0
    }

    fn as_path_tree_for_printing(&mut self) -> Option<&mut impl PathModuleTree<Def = Self::Def>> {
        self.0 as Option<&mut NeverModuleTree<_>>
    }
}

impl<T: Handle> VisibilityModuleTree for NeverModuleTree<T> {
    fn direct_module_child(&mut self, _def: Self::Def, _name: Symbol) -> Option<Self::Def> {
        self.0
    }
}

impl<T: Handle> PathModuleTree for NeverModuleTree<T> {
    fn single_child(
        &mut self,
        _def: Self::Def,
        _name: Symbol,
    ) -> Option<DefSingleChild<Self::Def>> {
        self.0
    }

    fn single_children(
        &mut self,
        _def: Self::Def,
    ) -> impl CxIterator<Self, Item = (Symbol, DefSingleChild<Self::Def>)> + use<T> {
        self.0 as CxIteratorNever<_>
    }

    fn glob_children(
        &mut self,
        _def: Self::Def,
    ) -> impl CxIterator<Self, Item = DefLink<Self::Def>> + use<T> {
        self.0 as CxIteratorNever<_>
    }
}

// === Path Printing === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct PathFmtOpts<T> {
    pub mode: PathFmtMode,
    pub in_scope: Option<T>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct PathFmtMode {
    pub path_chain: PreferredPathFormatChain,
    pub local_prefix_mode: LocalPathPrefixMode,
    pub foreign_prefix_mode: ForeignPathPrefixMode,
    pub allow_shortcuts: bool,
    pub verbose: bool,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum PreferredPathFormatChain {
    Canonical,
    PublicPath,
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

impl PathFmtMode {
    pub const CANONICAL_FOR_DIAG: PathFmtMode = PathFmtMode {
        path_chain: PreferredPathFormatChain::Canonical,
        local_prefix_mode: LocalPathPrefixMode::UseCrate,
        foreign_prefix_mode: ForeignPathPrefixMode::UseLocalName,
        allow_shortcuts: false,
        verbose: false,
    };

    pub const PUBLIC_FOR_DIAG: PathFmtMode = PathFmtMode {
        path_chain: PreferredPathFormatChain::PublicPath,
        local_prefix_mode: LocalPathPrefixMode::UseCrate,
        foreign_prefix_mode: ForeignPathPrefixMode::UseLocalName,
        allow_shortcuts: true,
        verbose: false,
    };

    pub const DEBUG_DISPLAY: PathFmtMode = PathFmtMode {
        path_chain: PreferredPathFormatChain::Canonical,
        local_prefix_mode: LocalPathPrefixMode::UseCrate,
        foreign_prefix_mode: ForeignPathPrefixMode::UseLocalName,
        allow_shortcuts: false,
        verbose: true,
    };

    #[must_use]
    pub const fn with_path_chain(mut self, mode: PreferredPathFormatChain) -> Self {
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
    pub const fn with_allow_shortcuts(mut self, allow_shortcuts: bool) -> Self {
        self.allow_shortcuts = allow_shortcuts;
        self
    }

    #[must_use]
    pub const fn with_verbose(mut self, verbose: bool) -> Self {
        self.verbose = verbose;
        self
    }

    #[must_use]
    pub const fn to_opts<T>(self, in_scope: Option<T>) -> PathFmtOpts<T> {
        PathFmtOpts {
            mode: self,
            in_scope,
        }
    }
}

#[derive(Debug)]
#[derive_where(Clone)]
struct PrintModuleAncestorIter<'a, T: BaseModuleTree> {
    resolver: &'a T,
    chain: PreferredPathFormatChain,
    curr: Option<T::Def>,
}

impl<'a, T: BaseModuleTree> PrintModuleAncestorIter<'a, T> {
    fn new(resolver: &'a T, chain: PreferredPathFormatChain, first: Option<T::Def>) -> Self {
        Self {
            resolver,
            chain,
            curr: first,
        }
    }
}

impl<T: BaseModuleTree> Iterator for PrintModuleAncestorIter<'_, T> {
    type Item = T::Def;

    fn next(&mut self) -> Option<Self::Item> {
        let curr = self.curr?;
        self.curr = self.resolver.parent_for_printing(curr, self.chain);

        Some(curr)
    }
}

fn format_item_path_into<T: BaseModuleTree>(
    resolver: &mut T,
    f: &mut (impl ?Sized + fmt::Write),
    opts: PathFmtOpts<T::Def>,
    target: T::Def,
) -> fmt::Result {
    let PathFmtMode {
        path_chain,
        local_prefix_mode,
        foreign_prefix_mode,
        allow_shortcuts,
        verbose,
    } = opts.mode;

    // TODO: print shortcuts
    // if let Some(shortcut_from_scope) = shortcut_from_scope
    //     && let Some(resolved) = FrozenModuleTree(s)
    //         .discover_resolutions(shortcut_from_scope)
    //         .unique_prioritizing(|| {})
    // {
    //     todo!()
    // }

    let mut ancestor_fmt = PrintModuleAncestorIter::new(resolver, path_chain, Some(target))
        .filter(|&part| {
            !matches!(
                resolver.disamb(part),
                DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot
            )
        })
        .map(|part| {
            let resolver = &*resolver;
            ErasedFormat::<[usize; 2]>::from_fn(move |f| {
                match resolver.disamb(part) {
                    DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot => unreachable!(),
                    DefIdDisamb::Module { name }
                    | DefIdDisamb::Trait { name }
                    | DefIdDisamb::Struct { name }
                    | DefIdDisamb::Enum { name }
                    | DefIdDisamb::EnumVariant { name }
                    | DefIdDisamb::Fn { name }
                    | DefIdDisamb::TypeAlias { name } => write!(f, "{name}")?,
                    DefIdDisamb::Impl { .. } => f.write_str("{impl}")?,
                    DefIdDisamb::BlockScope => f.write_str("{scope}")?,
                }

                if verbose {
                    f.write_str("#")?;
                    resolver.verbose_suffix_for_printing(f, part)?;
                }

                Ok(())
            })
        })
        .collect::<Vec<_>>();

    ancestor_fmt.reverse();

    let krate = resolver.krate_info_for_printing(target);
    let prefix = if krate.is_local.is_truthy() {
        match local_prefix_mode {
            LocalPathPrefixMode::UseName => {
                Some(format_lazy!(in [usize; 2]; "{}", krate.import_name))
            }
            LocalPathPrefixMode::UseCrate => Some(format_lazy!("crate")),
            LocalPathPrefixMode::Omit => None,
        }
    } else {
        match foreign_prefix_mode {
            ForeignPathPrefixMode::UseLocalName => Some(format_lazy!("{}", krate.import_name)),
        }
    };

    format_list_into(
        f,
        prefix.into_iter().chain(ancestor_fmt),
        SimpleListFormatGlue::TURBO_LIST,
    )?;

    Ok(())
}

// === Errors === //

#[derive(Debug, Copy, Clone)]
pub struct ResolverError<D> {
    pub starting_at: D,
    pub at_finger: D,
    pub part: AstPathPart,
    pub kind: ResolverErrorKind<D>,
}

#[derive(Debug, Copy, Clone)]
pub enum ResolverErrorKind<D> {
    // `crate` in paths can only be used in start position
    CrateCannotAppearHere,

    // `super` in paths can only be used in start position, after `self`, or after another `super`
    SuperCannotAppearHere,

    // too many leading `super` keywords within `<start path>`
    TooManySuper,

    // visibilities can only be restricted to ancestor modules
    NotAncestorForVisibility,

    // `<name>` not found in <kind> `<finger path>`
    NoSuchName,

    // `<name>` in `<finger path>` is not visible to `<start path>`
    NotVisible {
        link_span: Span,
        visibility: Visibility<D>,
    },

    // `<name>` in `<finger path>` is ambiguous
    AmbiguousByGlob {
        ambiguities: [(D, Span); 2],
    },
}

impl<D> From<ResolveFsmError> for ResolverErrorKind<D> {
    fn from(err: ResolveFsmError) -> Self {
        match err {
            ResolveFsmError::CrateCannotAppearHere => ResolverErrorKind::CrateCannotAppearHere,
            ResolveFsmError::SuperCannotAppearHere => ResolverErrorKind::SuperCannotAppearHere,
        }
    }
}

impl<D> From<ResolverLookupError<D>> for ResolverErrorKind<D> {
    fn from(err: ResolverLookupError<D>) -> Self {
        match err {
            ResolverLookupError::NotAncestorForVisibility => {
                ResolverErrorKind::NotAncestorForVisibility
            }
            ResolverLookupError::NoSuchName => ResolverErrorKind::NoSuchName,
            ResolverLookupError::NotVisible {
                link_span,
                visibility,
            } => ResolverErrorKind::NotVisible {
                link_span,
                visibility,
            },
            ResolverLookupError::AmbiguousByGlob { ambiguities } => {
                ResolverErrorKind::AmbiguousByGlob { ambiguities }
            }
        }
    }
}

impl<D: Handle> ResolverError<D> {
    pub fn to_diag(self, tree: &mut (impl ?Sized + BaseModuleTree<Def = D>)) -> HardDiag {
        let path_opts = PathFmtMode::CANONICAL_FOR_DIAG.to_opts(Some(self.starting_at));

        match self.kind {
            ResolverErrorKind::CrateCannotAppearHere => HardDiag::span_err(
                self.part.span(),
                "`crate` in paths can only be used in start position",
            ),
            ResolverErrorKind::SuperCannotAppearHere => HardDiag::span_err(
                self.part.span(),
                "`super` in paths can only be used in start position, after `self`, or after another `super`",
            ),
            ResolverErrorKind::TooManySuper => HardDiag::span_err(
                self.part.span(),
                format_args!(
                    "too many leading `super` keywords within {}",
                    tree.bare_what_path(path_opts, self.starting_at),
                ),
            ),
            ResolverErrorKind::NotAncestorForVisibility => HardDiag::span_err(
                self.part.span(),
                "visibilities can only be restricted to ancestor modules",
            ),
            ResolverErrorKind::NoSuchName => HardDiag::span_err(
                self.part.span(),
                format_args!(
                    "`{}` not found in {}",
                    self.part.raw().text,
                    tree.bare_what_path(path_opts, self.at_finger),
                ),
            ),
            ResolverErrorKind::NotVisible {
                link_span,
                visibility,
            } => {
                let Visibility::PubIn(scope) = visibility else {
                    unreachable!()
                };

                HardDiag::span_err(
                    self.part.span(),
                    format_args!(
                        "`{}` in {} is not visible to {}",
                        self.part.raw().text,
                        tree.bare_what_path(path_opts, self.at_finger),
                        tree.bare_what_path(path_opts, self.starting_at),
                    ),
                )
                .child(LeafDiag::span_note(
                    link_span,
                    format_args!(
                        "this is only visible to descendants of {}",
                        tree.bare_what_path(path_opts, scope),
                    ),
                ))
            }
            ResolverErrorKind::AmbiguousByGlob { ambiguities } => {
                let [(first, first_span), (other, other_span)] = ambiguities;

                HardDiag::span_err(
                    self.part.span(),
                    format_args!(
                        "`{}` in {} is ambiguous",
                        self.part.raw().text,
                        tree.bare_what_path(path_opts, self.at_finger)
                    ),
                )
                .child(LeafDiag::span_note(
                    first_span,
                    format_args!(
                        "first glob import resolves to {}",
                        tree.bare_what_path(path_opts, first),
                    ),
                ))
                .child(LeafDiag::span_note(
                    other_span,
                    format_args!(
                        "second glob import resolves to {}",
                        tree.bare_what_path(path_opts, other),
                    ),
                ))
            }
        }
    }
}

// === Common Resolver === //

mod fsm {
    use crate::{
        base::Symbol,
        syntax::ast::{AstPathPart, AstPathPartKind, AstPathPartKw},
    };

    #[derive(Debug, Copy, Clone, Default)]
    pub enum ResolveFsmState {
        #[default]
        Start,
        AcceptingSuper,
        AcceptingPath,
    }

    #[derive(Debug, Copy, Clone)]
    pub enum ResolveFsmAction {
        /// Warp to the root of the crate.
        WarpToCrateRoot,

        /// Warp to the parent module of the finger. If the finger is on a non-module, it should
        /// traverse to its first module ancestor, and find the parent of that—which is possibly not a
        /// module at all!
        WarpToModuleParent,

        /// Keep the finger (mostly) where it is.
        KeepAtSelf {
            /// If `true`, the finger should be normalized to the first ancestor which is actually a
            /// module.
            normalize_to_module: bool,
        },

        /// Lookup a child for the module.
        LookupChild {
            /// When this is `true`, if the finger is not a module, continue scanning its ancestors
            /// until we reach a module and, if that still fails to find anything, scan the prelude.
            scan_full_env: bool,

            /// The name of the child to lookup.
            name: Symbol,
        },
    }

    #[derive(Debug, Copy, Clone)]
    pub enum ResolveFsmError {
        // `crate` in paths can only be used in start position
        CrateCannotAppearHere,

        // `super` in paths can only be used in start position, after `self`, or after another `super`
        SuperCannotAppearHere,
    }

    impl ResolveFsmState {
        pub fn transition(
            &mut self,
            part: AstPathPart,
        ) -> Result<ResolveFsmAction, ResolveFsmError> {
            use ResolveFsmAction::*;
            use ResolveFsmState::*;

            let (next_state, action) = match part.kind() {
                AstPathPartKind::Keyword(_, AstPathPartKw::Crate) => match *self {
                    Start => (AcceptingPath, WarpToCrateRoot),
                    AcceptingSuper | AcceptingPath => {
                        return Err(ResolveFsmError::CrateCannotAppearHere);
                    }
                },
                AstPathPartKind::Keyword(_, AstPathPartKw::Super) => match *self {
                    Start | AcceptingSuper => (AcceptingSuper, WarpToModuleParent),
                    AcceptingPath => {
                        return Err(ResolveFsmError::SuperCannotAppearHere);
                    }
                },
                AstPathPartKind::Keyword(_, AstPathPartKw::Self_) => match *self {
                    Start => (
                        AcceptingSuper,
                        KeepAtSelf {
                            normalize_to_module: true,
                        },
                    ),
                    AcceptingSuper => (
                        AcceptingPath,
                        KeepAtSelf {
                            normalize_to_module: false,
                        },
                    ),
                    AcceptingPath => (
                        AcceptingPath,
                        KeepAtSelf {
                            normalize_to_module: false,
                        },
                    ),
                },
                AstPathPartKind::Regular(name) => match *self {
                    Start => (
                        AcceptingPath,
                        LookupChild {
                            scan_full_env: true,
                            name: name.text,
                        },
                    ),
                    AcceptingSuper => (
                        AcceptingPath,
                        LookupChild {
                            scan_full_env: false,
                            name: name.text,
                        },
                    ),
                    AcceptingPath => (
                        AcceptingPath,
                        LookupChild {
                            scan_full_env: false,
                            name: name.text,
                        },
                    ),
                },
            };

            *self = next_state;
            Ok(action)
        }
    }
}

pub trait ResolverMode<T>: Sized + 'static
where
    T: ?Sized + BaseModuleTree,
{
    fn lookup_no_scan(
        tree: &mut T,
        start: T::Def,
        finger: T::Def,
        name: Symbol,
    ) -> Result<T::Def, ResolverLookupError<T::Def>>;
}

#[derive(Debug, Copy, Clone)]
pub enum ResolverLookupError<D> {
    NotAncestorForVisibility,
    NoSuchName,
    NotVisible {
        link_span: Span,
        visibility: Visibility<D>,
    },
    AmbiguousByGlob {
        ambiguities: [(D, Span); 2],
    },
}

#[derive_where(Clone; D)]
pub struct Resolver<D, M> {
    _mode: PhantomData<fn(M) -> M>,
    start: D,
    finger: D,
    fsm_state: ResolveFsmState,
}

impl<'a, D, M> Resolver<D, M>
where
    D: Handle,
{
    pub fn new(start: D) -> Self {
        Self {
            _mode: PhantomData,
            start,
            finger: start,
            fsm_state: ResolveFsmState::default(),
        }
    }

    pub fn start(&self) -> D {
        self.start
    }

    pub fn finger(&self) -> D {
        self.finger
    }

    pub fn step<T>(
        &mut self,
        tree: &mut T,
        parts: impl IntoIterator<Item = AstPathPart>,
    ) -> Result<D, ResolverError<D>>
    where
        T: ?Sized + BaseModuleTree<Def = D>,
        M: ResolverMode<T>,
    {
        for part in parts {
            self.step_inner(tree, part).map_err(|kind| ResolverError {
                starting_at: self.start,
                at_finger: self.finger,
                part,
                kind,
            })?;
        }

        Ok(self.finger)
    }

    fn step_inner<T>(
        &mut self,
        tree: &mut T,
        part: AstPathPart,
    ) -> Result<(), ResolverErrorKind<T::Def>>
    where
        T: ?Sized + BaseModuleTree<Def = D>,
        M: ResolverMode<T>,
    {
        let action = self.fsm_state.transition(part).map_err(|err| match err {
            ResolveFsmError::CrateCannotAppearHere => ResolverErrorKind::CrateCannotAppearHere,
            ResolveFsmError::SuperCannotAppearHere => ResolverErrorKind::SuperCannotAppearHere,
        })?;

        match action {
            ResolveFsmAction::WarpToCrateRoot => {
                self.finger = tree.krate_root(self.finger);
            }
            ResolveFsmAction::WarpToModuleParent => {
                self.finger = tree
                    .module_parent(self.finger)
                    .ok_or(ResolverErrorKind::TooManySuper)?;
            }
            ResolveFsmAction::KeepAtSelf {
                normalize_to_module,
            } => {
                if normalize_to_module {
                    self.finger = tree.normalize_to_module(self.finger);
                }
            }
            ResolveFsmAction::LookupChild {
                scan_full_env: true,
                name,
            } => {
                // Scan the whole scope.
                loop {
                    match self.lookup_no_scan(tree, name) {
                        Ok(()) => return Ok(()),
                        Err(ResolverLookupError::NoSuchName) => {
                            if tree.disamb(self.finger).kind().is_module() {
                                break;
                            }

                            self.finger = tree.direct_parent(self.finger).unwrap();
                        }
                        Err(err) => return Err(err.into()),
                    }
                }

                // Try the prelude in a last-ditch effort.
                self.finger = tree.prelude_root(self.finger);
                return self.lookup_no_scan(tree, name).map_err(From::from);
            }
            ResolveFsmAction::LookupChild {
                scan_full_env: false,
                name,
            } => {
                return self.lookup_no_scan(tree, name).map_err(From::from);
            }
        }

        Ok(())
    }

    fn lookup_no_scan<T>(
        &mut self,
        tree: &mut T,
        name: Symbol,
    ) -> Result<(), ResolverLookupError<D>>
    where
        T: ?Sized + BaseModuleTree<Def = D>,
        M: ResolverMode<T>,
    {
        let target = M::lookup_no_scan(tree, self.start, self.finger, name)?;
        self.finger = target;
        Ok(())
    }
}

// === Visibility Resolver === //

pub type VisibilityResolverState<D> = Resolver<D, ResolverModeVisibility>;

pub struct ResolverModeVisibility(!);

impl<T> ResolverMode<T> for ResolverModeVisibility
where
    T: ?Sized + VisibilityModuleTree,
{
    fn lookup_no_scan(
        tree: &mut T,
        start: T::Def,
        finger: T::Def,
        name: Symbol,
    ) -> Result<T::Def, ResolverLookupError<T::Def>> {
        assert!(tree.is_descendant_of(start, finger));

        let child = tree
            .direct_module_child(finger, name)
            .ok_or(ResolverLookupError::NoSuchName)?;

        if !tree.is_descendant_of(start, child) {
            return Err(ResolverLookupError::NotAncestorForVisibility);
        }

        return Ok(child);
    }
}

// === Path Resolver === //

pub type PathResolver<D> = Resolver<D, ResolverModePath>;

pub struct ResolverModePath(!);

impl<T> ResolverMode<T> for ResolverModePath
where
    T: ?Sized + PathModuleTree,
{
    fn lookup_no_scan(
        tree: &mut T,
        start: T::Def,
        finger: T::Def,
        name: Symbol,
    ) -> Result<T::Def, ResolverLookupError<T::Def>> {
        path_lookup_no_scan_inner(tree, start, finger, name, &mut FastHashSet::default())
    }
}

fn path_lookup_no_scan_inner<T: ?Sized + PathModuleTree>(
    tree: &mut T,
    start: T::Def,
    finger: T::Def,
    name: Symbol,
    reentrant_glob_lookups: &mut FastHashSet<T::Def>,
) -> Result<T::Def, ResolverLookupError<T::Def>> {
    // Attempt to resolve a direct link.
    if let Some(child) = tree.single_child(finger, name) {
        if !tree.is_visible(start, child.link.visibility) {
            return Err(ResolverLookupError::NotVisible {
                link_span: child.link.span,
                visibility: child.link.visibility,
            });
        }

        return Ok(child.link.target);
    }

    // Otherwise, attempt to follow a global import.
    'glob_import: {
        // Ensure that we're not reentrantly trying to glob-import from the same module.
        if !reentrant_glob_lookups.insert(finger) {
            break 'glob_import;
        }

        // Collect resolutions
        let mut first_resolution = None::<(T::Def, Span)>;

        cbit::cbit!(
            for (tree, link) in tree.glob_children(finger).for_each(tree) {
                if !tree.is_visible(start, link.visibility) {
                    continue;
                }

                let resolution = match path_lookup_no_scan_inner(
                    tree,
                    start,
                    finger,
                    name,
                    reentrant_glob_lookups,
                ) {
                    Ok(v) => v,
                    Err(err @ ResolverLookupError::AmbiguousByGlob { .. }) => {
                        return Err(err);
                    }
                    Err(
                        ResolverLookupError::NotVisible { .. } | ResolverLookupError::NoSuchName,
                    ) => {
                        continue;
                    }
                    Err(ResolverLookupError::NotAncestorForVisibility) => unreachable!(),
                };

                if let Some((first_resolution, first_resolution_span)) = first_resolution {
                    if resolution != first_resolution {
                        return Err(ResolverLookupError::AmbiguousByGlob {
                            ambiguities: [
                                (first_resolution, first_resolution_span),
                                (resolution, link.span),
                            ],
                        });
                    }
                } else {
                    first_resolution = Some((resolution, link.span));
                }
            }
        );

        reentrant_glob_lookups.remove(&finger);

        // Ensure that our resolution is unambiguous.
        let Some((first, _first_span)) = first_resolution else {
            break 'glob_import;
        };

        return Ok(first);
    }

    // Nothing could provide this path part!
    Err(ResolverLookupError::NoSuchName)
}
