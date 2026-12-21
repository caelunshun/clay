use crate::{
    base::{Span, Symbol},
    symbol,
    syntax::{
        ast::{AstPathPart, AstPathPartKind, AstPathPartKw},
        defs2::{DefLink, DefSingleChild},
    },
    utils::mem::Handle,
};
use balsa::Session;
use derive_where::derive_where;
use std::marker::PhantomData;

// === Traits === //

#[derive(Debug, Copy, Clone)]
pub enum ResolverDefCategory {
    Module,
    Impl,
    Trait,
    Struct,
    Enum,
    EnumVariant,
    Fn,
    TypeAlias,
}

impl ResolverDefCategory {
    pub fn is_module(self) -> bool {
        matches!(self, ResolverDefCategory::Module)
    }

    pub fn bare_what(self) -> Symbol {
        match self {
            ResolverDefCategory::Module => symbol!("module"),
            ResolverDefCategory::Impl => symbol!("impl"),
            ResolverDefCategory::Trait => symbol!("trait"),
            ResolverDefCategory::Struct => symbol!("struct"),
            ResolverDefCategory::Enum => symbol!("enum"),
            ResolverDefCategory::EnumVariant => symbol!("enum variant"),
            ResolverDefCategory::Fn => symbol!("function"),
            ResolverDefCategory::TypeAlias => symbol!("type"),
        }
    }

    pub fn a_what(self) -> Symbol {
        match self {
            ResolverDefCategory::Module => symbol!("a module"),
            ResolverDefCategory::Impl => symbol!("an impl"),
            ResolverDefCategory::Trait => symbol!("a trait"),
            ResolverDefCategory::Struct => symbol!("a struct"),
            ResolverDefCategory::Enum => symbol!("an enum"),
            ResolverDefCategory::EnumVariant => symbol!("an enum variant"),
            ResolverDefCategory::Fn => symbol!("a function"),
            ResolverDefCategory::TypeAlias => symbol!("a type"),
        }
    }
}

pub trait BaseResolver<'sess> {
    type Def: Handle;

    fn session(&self) -> &'sess Session;

    fn categorize(&self, def: Self::Def) -> ResolverDefCategory;

    fn display_path(&self, def: Self::Def) -> String;

    fn parent(&self, def: Self::Def) -> Option<Self::Def>;

    fn krate_root(&self) -> Self::Def;

    fn prelude_root(&self) -> Self::Def;

    fn is_descendant_of(&self, ancestor: Self::Def, mut descendant: Self::Def) -> bool {
        loop {
            if ancestor == descendant {
                return true;
            }

            let Some(parent) = self.parent(descendant) else {
                return false;
            };

            descendant = parent;
        }
    }

    fn normalize_to_module(&self, mut def: Self::Def) -> Self::Def {
        while !self.categorize(def).is_module() {
            def = self.parent(def).unwrap();
        }

        def
    }
}

pub trait VisibilityResolver<'sess>: BaseResolver<'sess> {
    fn direct_module_child(&self, def: Self::Def, name: Symbol) -> Option<Self::Def>;

    fn vis_resolver(&self, start: Self::Def) -> VisResolverState<'_, 'sess, Self> {
        ResolverState::new(self, start)
    }
}

pub trait PathResolver<'sess>: BaseResolver<'sess> {
    fn single_child(&self, def: Self::Def, name: Symbol) -> Option<DefSingleChild<Self::Def>>;

    fn glob_children(&self, def: Self::Def) -> &[DefLink<Self::Def>];

    fn path_resolver(&self, start: Self::Def) -> PathResolverState<'_, 'sess, Self> {
        ResolverState::new(self, start)
    }
}

// === Common Resolver === //

#[derive(Debug, Copy, Clone, Default)]
pub enum PathResolveFsmState {
    #[default]
    Start,
    AcceptingSuper,
    AcceptingPath,
}

#[derive(Debug, Copy, Clone)]
pub enum PathResolveFsmAction {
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
pub enum PathResolveFsmError {
    // `crate` in paths can only be used in start position
    CrateCannotAppearHere,

    // `super` in paths can only be used in start position, after `self`, or after another `super`
    SuperCannotAppearHere,
}

impl PathResolveFsmState {
    pub fn transition(
        &mut self,
        part: AstPathPart,
    ) -> Result<PathResolveFsmAction, PathResolveFsmError> {
        use PathResolveFsmAction::*;
        use PathResolveFsmState::*;

        let (next_state, action) = match part.kind() {
            AstPathPartKind::Keyword(_, AstPathPartKw::Crate) => match *self {
                Start => (AcceptingPath, WarpToCrateRoot),
                AcceptingSuper | AcceptingPath => {
                    return Err(PathResolveFsmError::CrateCannotAppearHere);
                }
            },
            AstPathPartKind::Keyword(_, AstPathPartKw::Super) => match *self {
                Start | AcceptingSuper => (AcceptingSuper, WarpToModuleParent),
                AcceptingPath => {
                    return Err(PathResolveFsmError::SuperCannotAppearHere);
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
    AmbiguousByGlob([(Span, D); 2]),
}

impl<D> From<PathResolveFsmError> for ResolverErrorKind<D> {
    fn from(err: PathResolveFsmError) -> Self {
        match err {
            PathResolveFsmError::CrateCannotAppearHere => ResolverErrorKind::CrateCannotAppearHere,
            PathResolveFsmError::SuperCannotAppearHere => ResolverErrorKind::SuperCannotAppearHere,
        }
    }
}

impl<D> From<ResolverModeLookupError<D>> for ResolverErrorKind<D> {
    fn from(err: ResolverModeLookupError<D>) -> Self {
        match err {
            ResolverModeLookupError::NotAncestorForVisibility => {
                ResolverErrorKind::NotAncestorForVisibility
            }
            ResolverModeLookupError::NoSuchName => ResolverErrorKind::NoSuchName,
            ResolverModeLookupError::AmbiguousByGlob(v) => ResolverErrorKind::AmbiguousByGlob(v),
        }
    }
}

#[derive(Debug, Copy, Clone)]
pub enum ResolverModeLookupError<D> {
    NotAncestorForVisibility,
    NoSuchName,
    AmbiguousByGlob([(Span, D); 2]),
}

pub trait ResolverStateMode<'sess, R>: Sized + 'static
where
    R: ?Sized + BaseResolver<'sess>,
{
    fn lookup(
        resolver: &R,
        start: R::Def,
        finger: R::Def,
        name: Symbol,
    ) -> Result<R::Def, ResolverModeLookupError<R::Def>>;
}

#[derive_where(Clone)]
pub struct ResolverState<'a, 'sess, R, M>
where
    R: ?Sized + BaseResolver<'sess>,
    M: ResolverStateMode<'sess, R>,
{
    _marker: PhantomData<fn(M) -> M>,
    _session: PhantomData<&'sess Session>,
    resolver: &'a R,
    start: R::Def,
    finger: R::Def,
    fsm_state: PathResolveFsmState,
}

impl<'a, 'sess, R, M> ResolverState<'a, 'sess, R, M>
where
    R: ?Sized + BaseResolver<'sess>,
    M: ResolverStateMode<'sess, R>,
{
    pub fn new(resolver: &'a R, start: R::Def) -> Self {
        Self {
            _marker: PhantomData,
            _session: PhantomData,
            resolver,
            start,
            finger: start,
            fsm_state: PathResolveFsmState::default(),
        }
    }

    pub fn resolver(&self) -> &'a R {
        self.resolver
    }

    pub fn session(&self) -> &'sess Session {
        self.resolver.session()
    }

    pub fn start(&self) -> R::Def {
        self.start
    }

    pub fn finger(&self) -> R::Def {
        self.finger
    }

    pub fn step(&mut self, part: AstPathPart) -> Result<R::Def, ResolverError<R::Def>> {
        match self.step_inner(part) {
            Ok(()) => Ok(self.finger),
            Err(kind) => Err(ResolverError {
                starting_at: self.start,
                at_finger: self.finger,
                part,
                kind,
            }),
        }
    }

    fn step_inner(&mut self, part: AstPathPart) -> Result<(), ResolverErrorKind<R::Def>> {
        let action = self.fsm_state.transition(part)?;

        match action {
            PathResolveFsmAction::WarpToCrateRoot => {
                self.finger = self.resolver.krate_root();
            }
            PathResolveFsmAction::WarpToModuleParent => {
                self.finger = self.resolver.normalize_to_module(self.finger);
                self.finger = self
                    .resolver
                    .parent(self.finger)
                    .ok_or(ResolverErrorKind::TooManySuper)?;
            }
            PathResolveFsmAction::KeepAtSelf {
                normalize_to_module,
            } => {
                if normalize_to_module {
                    self.finger = self.resolver.normalize_to_module(self.finger);
                }
            }
            PathResolveFsmAction::LookupChild {
                scan_full_env: true,
                name,
            } => {
                // Scan the whole scope.
                loop {
                    match self.lookup_no_scan(name) {
                        Ok(()) => return Ok(()),
                        Err(ResolverModeLookupError::NoSuchName) => {
                            if self.resolver.categorize(self.finger).is_module() {
                                break;
                            }

                            self.finger = self.resolver.parent(self.finger).unwrap();
                        }
                        Err(err) => return Err(err.into()),
                    }
                }

                // Try the prelude in a last-ditch effort.
                self.finger = self.resolver.prelude_root();
                return self.lookup_no_scan(name).map_err(From::from);
            }
            PathResolveFsmAction::LookupChild {
                scan_full_env: false,
                name,
            } => {
                return self.lookup_no_scan(name).map_err(From::from);
            }
        }

        Ok(())
    }

    fn lookup_no_scan(&mut self, name: Symbol) -> Result<(), ResolverModeLookupError<R::Def>> {
        let target = M::lookup(self.resolver, self.start, self.finger, name)?;
        self.finger = target;
        Ok(())
    }
}

// === Visibility Resolver === //

pub type VisResolverState<'a, 'sess, R> = ResolverState<'a, 'sess, R, ResolverModeVis>;

pub struct ResolverModeVis(!);

impl<'sess, R> ResolverStateMode<'sess, R> for ResolverModeVis
where
    R: ?Sized + VisibilityResolver<'sess>,
{
    fn lookup(
        resolver: &R,
        start: R::Def,
        finger: R::Def,
        name: Symbol,
    ) -> Result<R::Def, ResolverModeLookupError<R::Def>> {
        assert!(resolver.is_descendant_of(start, finger));

        let child = resolver
            .direct_module_child(finger, name)
            .ok_or(ResolverModeLookupError::NoSuchName)?;

        if !resolver.is_descendant_of(start, child) {
            return Err(ResolverModeLookupError::NotAncestorForVisibility);
        }

        return Ok(child);
    }
}

// === Path Resolver === //

pub type PathResolverState<'a, 'sess, R> = ResolverState<'a, 'sess, R, ResolverModePath>;

pub struct ResolverModePath(!);

impl<'sess, R> ResolverStateMode<'sess, R> for ResolverModePath
where
    R: ?Sized + PathResolver<'sess>,
{
    fn lookup(
        resolver: &R,
        start: R::Def,
        finger: R::Def,
        name: Symbol,
    ) -> Result<R::Def, ResolverModeLookupError<R::Def>> {
        todo!()
    }
}
