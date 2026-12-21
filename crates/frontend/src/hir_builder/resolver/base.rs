use crate::{
    base::Symbol,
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

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum ResolverCategory {
    Module,
    Impl,
    Trait,
    Struct,
    Enum,
    EnumVariant,
    Fn,
    TypeAlias,
}

impl ResolverCategory {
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
        }
    }
}

pub trait BaseResolver<'sess> {
    type Def: Handle;

    fn session(&self) -> &'sess Session;

    fn categorize(&self, def: Self::Def) -> ResolverCategory;

    fn display_path(&self, def: Self::Def) -> String;

    fn parent(&self, def: Self::Def) -> Option<Self::Def>;

    fn krate_root(&self) -> Self::Def;
}

pub trait VisibilityResolver<'sess>: BaseResolver<'sess> {
    fn module_child(&self, def: Self::Def, name: Symbol) -> Option<Self::Def>;

    fn resolver(&self, scope: Self::Def) -> VisResolverState<'_, 'sess, Self> {
        ResolverState::new(self, scope)
    }
}

pub trait PathResolver<'sess>: BaseResolver<'sess> {
    fn prelude(&self) -> Self::Def;

    fn single_child(&self, def: Self::Def, name: Symbol) -> Option<DefSingleChild<Self::Def>>;

    fn glob_children(&self, def: Self::Def) -> &[DefLink<Self::Def>];

    fn resolver(&self, scope: Self::Def) -> PathResolverState<'_, 'sess, Self> {
        ResolverState::new(self, scope)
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
    WarpToCrateRoot,
    WarpToModuleParent,
    LookupChild(Symbol),
    NoOpKeepFinger,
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
                Start => (AcceptingSuper, NoOpKeepFinger),
                AcceptingSuper => (AcceptingPath, NoOpKeepFinger),
                AcceptingPath => (AcceptingPath, NoOpKeepFinger),
            },
            AstPathPartKind::Regular(child) => (AcceptingPath, LookupChild(child.text)),
        };

        *self = next_state;
        Ok(action)
    }
}

pub trait ResolverStateMode<'sess, R: ?Sized + BaseResolver<'sess>>: Sized + 'static {
    type Error;

    fn step(
        this: &mut ResolverState<'_, 'sess, R, Self>,
        part: AstPathPart,
    ) -> Result<R::Def, Self::Error>;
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
    scope: R::Def,
    finger: R::Def,
    fsm_state: PathResolveFsmState,
}

impl<'a, 'sess, R, M> ResolverState<'a, 'sess, R, M>
where
    R: ?Sized + BaseResolver<'sess>,
    M: ResolverStateMode<'sess, R>,
{
    pub fn new(resolver: &'a R, scope: R::Def) -> Self {
        Self {
            _marker: PhantomData,
            _session: PhantomData,
            resolver,
            scope,
            finger: scope,
            fsm_state: PathResolveFsmState::default(),
        }
    }

    pub fn resolver(&self) -> &'a R {
        self.resolver
    }

    pub fn session(&self) -> &'sess Session {
        self.resolver.session()
    }

    pub fn scope(&self) -> R::Def {
        self.scope
    }

    pub fn finger(&self) -> R::Def {
        self.finger
    }

    pub fn step(&mut self, part: AstPathPart) -> Result<R::Def, M::Error> {
        M::step(self, part)
    }
}

// === Visibility Resolver === //

pub type VisResolverState<'a, 'sess, R> = ResolverState<'a, 'sess, R, ResolverModeVis>;

pub struct ResolverModeVis(!);

impl<'sess, R> ResolverStateMode<'sess, R> for ResolverModeVis
where
    R: ?Sized + VisibilityResolver<'sess>,
{
    type Error = ();

    fn step(
        this: &mut ResolverState<'_, 'sess, R, Self>,
        part: AstPathPart,
    ) -> Result<R::Def, Self::Error> {
        todo!()
    }
}

// === Path Resolver === //

pub type PathResolverState<'a, 'sess, R> = ResolverState<'a, 'sess, R, ResolverModePath>;

pub struct ResolverModePath(!);

impl<'sess, R> ResolverStateMode<'sess, R> for ResolverModePath
where
    R: ?Sized + PathResolver<'sess>,
{
    type Error = ();

    fn step(
        this: &mut ResolverState<'_, 'sess, R, Self>,
        part: AstPathPart,
    ) -> Result<R::Def, Self::Error> {
        todo!()
    }
}
