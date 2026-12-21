use crate::{
    base::{Diag, LeafDiag, Span, Symbol},
    bool_enum,
    hir_builder::resolver::{
        BaseModuleTree, FrozenModuleTree, PathModuleTree, ResolverCategory, VisibilityModuleTree,
    },
    symbol,
    syntax::{
        ast::{AstBarePath, AstVisibility, AstVisibilityKind, Ident},
        defs2::{CrateId, DefId, DefLink, DefSingleChild, DefSingleChildKind, Visibility},
    },
};
use balsa::Session;
use clay_core::FastIndexMap;
use index_vec::{IndexVec, define_index_type};
use std::mem;

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AnyDefId {
    Local(BuilderDefId),
    Extern(DefId),
}

define_index_type! {
    pub struct BuilderDefId = u32;
}

impl BuilderDefId {
    pub const ROOT: Self = BuilderDefId { _raw: 0 };
    pub const PRELUDE: Self = BuilderDefId { _raw: 1 };
}

pub struct BuilderModuleTree<'sess> {
    session: &'sess Session,
    definitions: IndexVec<BuilderDefId, BuilderDef>,
}

struct BuilderDef {
    parent: Option<BuilderDefId>,
    category: ResolverCategory,
    name: Option<Ident>,
    canonical_path: Option<Symbol>,
    single_children: FastIndexMap<Symbol, BuilderSingleChild>,
    glob_children: Vec<BuilderGlobChild>,
}

struct BuilderSingleChild {
    name: Ident,
    visibility: BuilderVisibility,
    target: CachedPath,
    child_kind: DefSingleChildKind,
}

struct BuilderGlobChild {
    span: Span,
    visibility: BuilderVisibility,
    target: CachedPath,
}

enum CachedPath {
    Ignore,
    Unresolved(AstBarePath),
    Resolved(AnyDefId),
}

#[derive(Clone)]
enum BuilderVisibility {
    Pub,
    PubInResolved(BuilderDefId),
    PubInUnresolved(AstBarePath),
}

impl BuilderVisibility {
    fn from_ast(self_mod: BuilderDefId, ast: AstVisibility) -> Self {
        match ast.kind {
            AstVisibilityKind::Implicit | AstVisibilityKind::Priv => {
                BuilderVisibility::PubInResolved(self_mod)
            }
            AstVisibilityKind::Pub => BuilderVisibility::Pub,
            AstVisibilityKind::PubIn(path) => BuilderVisibility::PubInUnresolved(path),
        }
    }

    fn unwrap_resolved(&self) -> Visibility<BuilderDefId> {
        match *self {
            BuilderVisibility::Pub => Visibility::Pub,
            BuilderVisibility::PubInResolved(target) => Visibility::PubIn(target),
            BuilderVisibility::PubInUnresolved(_) => unreachable!(),
        }
    }
}

impl<'a> BuilderModuleTree<'a> {
    pub fn new(s: &'a Session) -> Self {
        Self {
            session: s,
            definitions: IndexVec::from_iter([
                BuilderDef {
                    parent: None,
                    category: ResolverCategory::Module,
                    name: None,
                    canonical_path: None,
                    glob_children: Vec::new(),
                    single_children: FastIndexMap::default(),
                },
                BuilderDef {
                    parent: None,
                    category: ResolverCategory::Module,
                    name: Some(Ident::new(Span::DUMMY, symbol!("prelude"))),
                    canonical_path: None,
                    glob_children: Vec::new(),
                    single_children: FastIndexMap::default(),
                },
            ]),
        }
    }

    fn push_direct_use(&mut self, target: BuilderDefId, direct: BuilderSingleChild) {
        let target_category = self.definitions[target].category;

        match self.definitions[target]
            .single_children
            .entry(direct.name.text)
        {
            indexmap::map::Entry::Vacant(entry) => {
                entry.insert(direct);
            }
            indexmap::map::Entry::Occupied(entry) => {
                Diag::span_err(
                    direct.name.span,
                    format_args!(
                        "name `{}` used more than once in {}",
                        direct.name.text,
                        target_category.bare_what(),
                    ),
                )
                .child(LeafDiag::span_note(
                    entry.get().name.span,
                    "name previously used here",
                ))
                .emit();
            }
        }
    }

    pub fn push_named_item(
        &mut self,
        parent: BuilderDefId,
        visibility: AstVisibility,
        category: ResolverCategory,
        name: Ident,
    ) -> BuilderDefId {
        let child = self.definitions.push(BuilderDef {
            parent: Some(parent),
            category,
            name: Some(name),
            canonical_path: None,
            glob_children: Vec::new(),
            single_children: FastIndexMap::default(),
        });

        self.push_direct_use(
            parent,
            BuilderSingleChild {
                name,
                visibility: BuilderVisibility::from_ast(parent, visibility),
                target: CachedPath::Resolved(AnyDefId::Local(child)),
                child_kind: DefSingleChildKind::Owned,
            },
        );

        child
    }

    pub fn push_unnamed_item(
        &mut self,
        parent: BuilderDefId,
        category: ResolverCategory,
        name: Option<Ident>,
    ) -> BuilderDefId {
        self.definitions.push(BuilderDef {
            parent: Some(parent),
            category,
            name,
            canonical_path: None,
            glob_children: Vec::new(),
            single_children: FastIndexMap::default(),
        })
    }

    pub fn push_glob_use(
        &mut self,
        parent: BuilderDefId,
        visibility: AstVisibility,
        path: AstBarePath,
    ) {
        self.definitions[parent]
            .glob_children
            .push(BuilderGlobChild {
                span: path.span,
                visibility: BuilderVisibility::from_ast(parent, visibility),
                target: CachedPath::Unresolved(path),
            });
    }

    pub fn push_glob_external_use(
        &mut self,
        parent: BuilderDefId,
        span: Span,
        visibility: AstVisibility,
        target: DefId,
    ) {
        self.definitions[parent]
            .glob_children
            .push(BuilderGlobChild {
                span,
                visibility: BuilderVisibility::from_ast(parent, visibility),
                target: CachedPath::Resolved(AnyDefId::Extern(target)),
            });
    }

    pub fn push_single_use(
        &mut self,
        parent: BuilderDefId,
        visibility: AstVisibility,
        name: Ident,
        path: AstBarePath,
    ) {
        self.push_direct_use(
            parent,
            BuilderSingleChild {
                name,
                visibility: BuilderVisibility::from_ast(parent, visibility),
                target: CachedPath::Unresolved(path),
                child_kind: DefSingleChildKind::Use,
            },
        )
    }

    pub fn push_single_external_use(
        &mut self,
        parent: BuilderDefId,
        visibility: AstVisibility,
        name: Ident,
        target: DefId,
    ) {
        self.push_direct_use(
            parent,
            BuilderSingleChild {
                name,
                visibility: BuilderVisibility::from_ast(parent, visibility),
                target: CachedPath::Resolved(AnyDefId::Extern(target)),
                child_kind: DefSingleChildKind::Use,
            },
        )
    }

    pub fn freeze_and_check(mut self) -> CrateId {
        let s = self.session;
        let db = s.db();

        // Determine canonical paths for each module.
        for def_id in self.definitions.indices() {
            match self.definitions[def_id].parent {
                Some(parent) => {
                    let parent_name = self.definitions[parent].canonical_path.unwrap();

                    if let Some(own_name) = self.definitions[def_id].name {
                        if parent_name.text(s.db()).is_empty() {
                            self.definitions[def_id].canonical_path = Some(own_name.text);
                        } else {
                            self.definitions[def_id].canonical_path =
                                Some(Symbol::new(&format!("{parent_name}::{}", own_name.text)));
                        }
                    } else {
                        self.definitions[def_id].canonical_path = Some(parent_name);
                    }
                }
                None => {
                    self.definitions[def_id].canonical_path = Some(symbol!(""));
                }
            }
        }

        // Resolve visibilities.
        for def_id in self.definitions.indices() {
            fn resolve_visibility(
                tree: &mut BuilderModuleTree,
                within: BuilderDefId,
                fetch: impl for<'a> Fn(&'a mut BuilderModuleTree<'_>) -> &'a mut BuilderVisibility,
            ) {
                let vis = fetch(tree);

                if !matches!(vis, BuilderVisibility::PubInUnresolved(_)) {
                    return;
                }

                let BuilderVisibility::PubInUnresolved(path) =
                    mem::replace(vis, BuilderVisibility::Pub)
                else {
                    return;
                };

                let Ok(target) = ModuleTreeVisibilityCx(tree)
                    .resolve_visibility(within, path.parts.iter().copied())
                else {
                    // (leave the visibility as `pub`)
                    return;
                };

                *fetch(tree) = BuilderVisibility::PubInResolved(target);
            }

            for use_idx in 0..self.definitions[def_id].single_children.len() {
                resolve_visibility(&mut self, def_id, |tree| {
                    &mut tree.definitions[def_id].single_children[use_idx].visibility
                });
            }

            for use_idx in 0..self.definitions[def_id].glob_children.len() {
                resolve_visibility(&mut self, def_id, |tree| {
                    &mut tree.definitions[def_id].glob_children[use_idx].visibility
                });
            }
        }

        // Resolve use paths.
        for def_id in self.definitions.indices() {
            for use_idx in 0..self.definitions[def_id].single_children.len() {
                _ = ModuleTreeSolverCx(&mut self).resolve_and_cache_path(
                    def_id,
                    |tree| &mut tree.0.definitions[def_id].single_children[use_idx].target,
                    StashPathForGlobUse::No,
                );
            }

            for use_idx in 0..self.definitions[def_id].glob_children.len() {
                _ = ModuleTreeSolverCx(&mut self).resolve_and_cache_path(
                    def_id,
                    |tree| &mut tree.0.definitions[def_id].glob_children[use_idx].target,
                    StashPathForGlobUse::Yes,
                );
            }
        }

        // Create the entire frozen graph
        todo!()
    }

    fn local_path(&self, target: BuilderDefId) -> String {
        // ItemPathFmt {
        //     prefix,
        //     main_part: self.items[target].canonical_path.unwrap(),
        // }
        todo!()
    }
}

#[derive(Copy, Clone)]
struct ModuleTreeVisibilityCx<'a>(&'a BuilderModuleTree<'a>);

impl BaseModuleTree for ModuleTreeVisibilityCx<'_> {
    type Def = BuilderDefId;

    fn categorize(&mut self, def: Self::Def) -> ResolverCategory {
        self.0.definitions[def].category
    }

    fn display_path(&mut self, def: Self::Def) -> String {
        self.0.local_path(def)
    }

    fn direct_parent(&mut self, def: Self::Def) -> Option<Self::Def> {
        self.0.definitions[def].parent
    }

    fn krate_root(&mut self, _def: Self::Def) -> Self::Def {
        BuilderDefId::ROOT
    }

    fn prelude_root(&mut self, _def: Self::Def) -> Self::Def {
        BuilderDefId::PRELUDE
    }
}

impl VisibilityModuleTree for ModuleTreeVisibilityCx<'_> {
    fn direct_module_child(&mut self, def: Self::Def, name: Symbol) -> Option<Self::Def> {
        self.0.definitions[def]
            .single_children
            .get(&name)
            .filter(|node| node.child_kind == DefSingleChildKind::Owned)
            .map(|node| match node.target {
                CachedPath::Resolved(AnyDefId::Local(child)) => child,
                _ => unreachable!(),
            })
    }
}

struct ModuleTreeSolverCx<'a, 'b>(&'a mut BuilderModuleTree<'b>);

impl BaseModuleTree for ModuleTreeSolverCx<'_, '_> {
    type Def = AnyDefId;

    fn categorize(&mut self, def: Self::Def) -> ResolverCategory {
        match def {
            AnyDefId::Local(def) => self.0.definitions[def].category,
            AnyDefId::Extern(def) => FrozenModuleTree(self.0.session).categorize(def),
        }
    }

    fn display_path(&mut self, def: Self::Def) -> String {
        match def {
            AnyDefId::Local(def) => self.0.local_path(def),
            AnyDefId::Extern(def) => FrozenModuleTree(self.0.session).display_path(def),
        }
    }

    fn direct_parent(&mut self, def: Self::Def) -> Option<Self::Def> {
        match def {
            AnyDefId::Local(def) => self.0.definitions[def].parent.map(AnyDefId::Local),
            AnyDefId::Extern(def) => FrozenModuleTree(self.0.session)
                .direct_parent(def)
                .map(AnyDefId::Extern),
        }
    }

    fn krate_root(&mut self, def: Self::Def) -> Self::Def {
        match def {
            AnyDefId::Local(_) => AnyDefId::Local(BuilderDefId::ROOT),
            AnyDefId::Extern(did) => {
                AnyDefId::Extern(FrozenModuleTree(self.0.session).krate_root(did))
            }
        }
    }

    fn prelude_root(&mut self, def: Self::Def) -> Self::Def {
        match def {
            AnyDefId::Local(_) => AnyDefId::Local(BuilderDefId::PRELUDE),
            AnyDefId::Extern(did) => {
                AnyDefId::Extern(FrozenModuleTree(self.0.session).prelude_root(did))
            }
        }
    }
}

impl PathModuleTree for ModuleTreeSolverCx<'_, '_> {
    fn single_child(&mut self, def: Self::Def, name: Symbol) -> Option<DefSingleChild<Self::Def>> {
        let def = match def {
            AnyDefId::Local(def) => def,
            AnyDefId::Extern(def) => {
                return FrozenModuleTree(self.0.session)
                    .single_child(def, name)
                    .map(|res| res.map_target(AnyDefId::Extern));
            }
        };

        let single_child = self.0.definitions[def].single_children.get(&name)?;

        let kind = single_child.child_kind;
        let span = single_child.name.span;
        let visibility = single_child
            .visibility
            .unwrap_resolved()
            .map_target(AnyDefId::Local);

        let target = self.resolve_and_cache_path(
            def,
            |tree| &mut tree.0.definitions[def].single_children[&name].target,
            StashPathForGlobUse::No,
        )?;

        Some(DefSingleChild {
            kind,
            link: DefLink {
                span,
                target,
                visibility,
            },
        })
    }

    fn glob_child_count(&mut self, def: Self::Def) -> usize {
        match def {
            AnyDefId::Local(def) => self.0.definitions[def].glob_children.len(),
            AnyDefId::Extern(def) => FrozenModuleTree(self.0.session).glob_child_count(def),
        }
    }

    fn glob_child(&mut self, def: Self::Def, idx: usize) -> Option<DefLink<Self::Def>> {
        let def = match def {
            AnyDefId::Local(def) => def,
            AnyDefId::Extern(def) => {
                return FrozenModuleTree(self.0.session)
                    .glob_child(def, idx)
                    .map(|res| res.map_target(AnyDefId::Extern));
            }
        };

        let glob_child = &self.0.definitions[def].glob_children[idx];
        let span = glob_child.span;
        let visibility = glob_child
            .visibility
            .unwrap_resolved()
            .map_target(AnyDefId::Local);

        let target = self.resolve_and_cache_path(
            def,
            |tree| &mut tree.0.definitions[def].glob_children[idx].target,
            StashPathForGlobUse::No,
        )?;

        Some(DefLink {
            span,
            target,
            visibility,
        })
    }
}

bool_enum! {
    pub enum StashPathForGlobUse {
        true => Yes;
        false => No;
    }
}

impl ModuleTreeSolverCx<'_, '_> {
    fn resolve_and_cache_path(
        &mut self,
        path_owner: BuilderDefId,
        fetch: impl Fn(&mut Self) -> &mut CachedPath,
        for_glob_use: StashPathForGlobUse,
    ) -> Option<AnyDefId> {
        let path = fetch(self);

        match path {
            CachedPath::Ignore => return None,
            CachedPath::Unresolved(_) => {
                // (fallthrough)
            }
            CachedPath::Resolved(resolved) => return Some(*resolved),
        }

        let CachedPath::Unresolved(path) = mem::replace(path, CachedPath::Ignore) else {
            unreachable!()
        };

        let target =
            match self.resolve_path(AnyDefId::Local(path_owner), path.parts.iter().copied()) {
                Ok(target) => target,
                Err(err) => {
                    // TODO: emit diagnostic

                    // (leave the path as `Ignore`)
                    return None;
                }
            };

        if for_glob_use.is_truthy() {
            if target == AnyDefId::Local(path_owner) {
                // TODO: emit diagnostic

                // (leave the path as `Ignore`)
                return None;
            }

            match self.categorize(target) {
                ResolverCategory::Module | ResolverCategory::Enum => {
                    // (fallthrough)
                }
                ResolverCategory::Impl
                | ResolverCategory::Trait
                | ResolverCategory::Struct
                | ResolverCategory::EnumVariant
                | ResolverCategory::Fn
                | ResolverCategory::TypeAlias
                | ResolverCategory::BlockScope => {
                    // TODO: emit diagnostic

                    // (leave the path as `Ignore`)
                    return None;
                }
            }
        }

        *fetch(self) = CachedPath::Resolved(target);

        Some(target)
    }
}
