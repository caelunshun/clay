use crate::{
    base::{Span, Symbol},
    symbol,
    syntax::{
        ast::{AstPathPart, AstPathPartKind, AstPathPartKw},
        defs2::{DefLink, DefSingleChild, Visibility},
    },
    utils::mem::Handle,
};
use clay_core::FastHashSet;
use derive_where::derive_where;
use std::marker::PhantomData;

// === Traits === //

#[derive(Debug, Copy, Clone)]
pub enum ResolverCategory {
    Module,
    Impl,
    Trait,
    Struct,
    Enum,
    EnumVariant,
    Fn,
    TypeAlias,
    BlockScope,
}

impl ResolverCategory {
    pub fn is_module(self) -> bool {
        matches!(self, ResolverCategory::Module)
    }

    pub fn bare_what(self) -> Symbol {
        match self {
            ResolverCategory::Module => symbol!("module"),
            ResolverCategory::Impl => symbol!("impl"),
            ResolverCategory::Trait => symbol!("trait"),
            ResolverCategory::Struct => symbol!("struct"),
            ResolverCategory::Enum => symbol!("enum"),
            ResolverCategory::EnumVariant => symbol!("enum variant"),
            ResolverCategory::Fn => symbol!("function"),
            ResolverCategory::TypeAlias => symbol!("type"),
            ResolverCategory::BlockScope => symbol!("block scope"),
        }
    }

    pub fn a_what(self) -> Symbol {
        match self {
            ResolverCategory::Module => symbol!("a module"),
            ResolverCategory::Impl => symbol!("an impl"),
            ResolverCategory::Trait => symbol!("a trait"),
            ResolverCategory::Struct => symbol!("a struct"),
            ResolverCategory::Enum => symbol!("an enum"),
            ResolverCategory::EnumVariant => symbol!("an enum variant"),
            ResolverCategory::Fn => symbol!("a function"),
            ResolverCategory::TypeAlias => symbol!("a type"),
            ResolverCategory::BlockScope => symbol!("a block scope"),
        }
    }
}

pub trait BaseModuleTree {
    type Def: Handle;

    fn categorize(&mut self, def: Self::Def) -> ResolverCategory;

    fn display_path(&mut self, def: Self::Def) -> String;

    fn direct_parent(&mut self, def: Self::Def) -> Option<Self::Def>;

    fn krate_root(&mut self, def: Self::Def) -> Self::Def;

    fn prelude_root(&mut self, def: Self::Def) -> Self::Def;

    fn is_descendant_of(&mut self, ancestor: Self::Def, mut descendant: Self::Def) -> bool {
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

    fn normalize_to_module(&mut self, mut def: Self::Def) -> Self::Def {
        while !self.categorize(def).is_module() {
            def = self.direct_parent(def).unwrap();
        }

        def
    }

    fn module_parent(&mut self, def: Self::Def) -> Option<Self::Def> {
        let def = self.normalize_to_module(def);
        self.direct_parent(def)
    }

    fn is_visible(&mut self, start: Self::Def, visibility: Visibility<Self::Def>) -> bool {
        match visibility {
            Visibility::Pub => true,
            Visibility::PubIn(target) => self.is_descendant_of(target, start),
        }
    }

    fn ancestors(&mut self, mut def: Self::Def) -> Vec<Self::Def> {
        let mut collector = Vec::new();

        loop {
            collector.push(def);

            let Some(parent) = self.direct_parent(def) else {
                break;
            };

            def = parent;
        }

        collector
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

    fn glob_child_count(&mut self, def: Self::Def) -> usize;

    fn glob_child(&mut self, def: Self::Def, idx: usize) -> Option<DefLink<Self::Def>>;

    fn resolve_path(
        &mut self,
        start: Self::Def,
        path: impl IntoIterator<Item = AstPathPart>,
    ) -> Result<Self::Def, ResolverError<Self::Def>> {
        PathResolver::new(start).step(self, path)
    }
}

// === Common Resolver === //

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
    pub fn transition(&mut self, part: AstPathPart) -> Result<ResolveFsmAction, ResolveFsmError> {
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

    // too many leading `super` keywords within `...`
    TooManySuper,

    // visibilities can only be restricted to ancestor modules
    NotAncestorForVisibility,

    NoSuchName,
    NotVisible {
        span: Span,
        visibility: Visibility<D>,
    },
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
            ResolverLookupError::NotVisible { span, visibility } => {
                ResolverErrorKind::NotVisible { span, visibility }
            }
            ResolverLookupError::AmbiguousByGlob { ambiguities } => {
                ResolverErrorKind::AmbiguousByGlob { ambiguities }
            }
        }
    }
}

#[derive(Debug, Copy, Clone)]
pub enum ResolverLookupError<D> {
    NotAncestorForVisibility,
    NoSuchName,
    NotVisible {
        span: Span,
        visibility: Visibility<D>,
    },
    AmbiguousByGlob {
        ambiguities: [(D, Span); 2],
    },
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
        let action = self.fsm_state.transition(part)?;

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
                            if tree.categorize(self.finger).is_module() {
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
                span: child.link.span,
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

        for link_idx in 0..tree.glob_child_count(finger) {
            let Some(link) = tree.glob_child(finger, link_idx) else {
                continue;
            };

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
                Err(ResolverLookupError::NotVisible { .. } | ResolverLookupError::NoSuchName) => {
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
