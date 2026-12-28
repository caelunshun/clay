use crate::{
    base::Symbol,
    format_lazy,
    hir_builder::resolver::PathModuleTree,
    syntax::defs2::{CrateIsLocal, DefIdDisamb},
    utils::{
        format::{ErasedFormat, SimpleListFormatGlue, format_list_into},
        mem::Handle,
    },
};
use derive_where::derive_where;
use std::fmt;

// === ModulePathFormatter === //

pub trait ModulePathFormatter: Sized {
    type Def: Handle;
    type OptModuleTree: PathModuleTree<Def = Self::Def>;

    fn krate_info(&self, def: Self::Def) -> ModulePathCrateInfo;

    fn disamb(&self, def: Self::Def) -> DefIdDisamb;

    fn parent(&self, def: Self::Def, chain: PreferredPathFormatChain) -> Option<Self::Def>;

    fn write_verbose(&self, f: &mut fmt::Formatter<'_>, def: Self::Def) -> fmt::Result;

    fn path(&self, opts: PathFmtOpts<Self::Def>, target: Self::Def) -> impl fmt::Display {
        fmt::from_fn(move |f| self.format_path(f, opts, target))
    }

    fn shortcut_module_tree(&self) -> Self::OptModuleTree;

    fn format_path(
        &self,
        f: &mut fmt::Formatter,
        opts: PathFmtOpts<Self::Def>,
        target: Self::Def,
    ) -> fmt::Result {
        let PathFmtMode {
            path_chain,
            local_prefix_mode,
            foreign_prefix_mode,
            allow_shortcuts,
            verbose,
        } = opts.mode;

        // if let Some(shortcut_from_scope) = shortcut_from_scope
        //     && let Some(resolved) = FrozenModuleTree(s)
        //         .discover_resolutions(shortcut_from_scope)
        //         .unique_prioritizing(|| {})
        // {
        //     todo!()
        // }

        let mut ancestor_fmt = DefAncestorIter::new(self, path_chain, Some(target))
            .filter(|&part| {
                !matches!(
                    self.disamb(part),
                    DefIdDisamb::ModuleRoot | DefIdDisamb::PreludeRoot
                )
            })
            .map(|part| {
                ErasedFormat::<[usize; 2]>::from_fn(move |f| {
                    match self.disamb(part) {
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
                        self.write_verbose(f, part)?;
                    }

                    Ok(())
                })
            })
            .collect::<Vec<_>>();

        ancestor_fmt.reverse();

        let krate = self.krate_info(target);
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
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct ModulePathCrateInfo {
    pub is_local: CrateIsLocal,
    pub import_name: Symbol,
}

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
pub struct DefAncestorIter<'a, T: ModulePathFormatter> {
    formatter: &'a T,
    chain: PreferredPathFormatChain,
    curr: Option<T::Def>,
}

impl<'a, T: ModulePathFormatter> DefAncestorIter<'a, T> {
    pub fn new(formatter: &'a T, chain: PreferredPathFormatChain, first: Option<T::Def>) -> Self {
        Self {
            formatter,
            chain,
            curr: first,
        }
    }

    pub fn chain(&self) -> PreferredPathFormatChain {
        self.chain
    }
}

impl<T: ModulePathFormatter> Iterator for DefAncestorIter<'_, T> {
    type Item = T::Def;

    fn next(&mut self) -> Option<Self::Item> {
        let curr = self.curr?;
        self.curr = self.formatter.parent(curr, self.chain);

        Some(curr)
    }
}
