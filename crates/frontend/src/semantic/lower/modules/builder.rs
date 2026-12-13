use crate::{
    base::{Diag, LeafDiag, Span, Symbol},
    parse::{
        ast::{AstBarePath, AstVisibility, AstVisibilityKind},
        token::Ident,
    },
    semantic::{
        lower::modules::{
            FrozenModuleResolver, ItemCategory, ItemPathFmt, ItemPurpose, PathResolver,
            StepLookupError, VisibilityResolver,
        },
        syntax::{Crate, DirectUse, GlobUse, Item, Visibility},
    },
    symbol,
};
use balsa::{LateInit, Obj, Session};
use clay_core::FastIndexMap;
use index_vec::{IndexVec, define_index_type};
use salsa::SalsaValue;
use std::mem;

// === Handles === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AnyItemId<'db> {
    Local(BuilderItemId),
    Extern(Obj<'db, Item<'db>>),
}

define_index_type! {
    pub struct BuilderItemId = u32;
}

impl BuilderItemId {
    pub const ROOT: Self = BuilderItemId { _raw: 0 };
    pub const PRELUDE: Self = BuilderItemId { _raw: 1 };
}

// === BuilderModuleTree === //

pub struct BuilderModuleTree<'db> {
    session: &'db Session,
    items: IndexVec<BuilderItemId, BuilderItem<'db>>,
}

#[derive(SalsaValue)]
struct BuilderItem<'db> {
    direct_parent: Option<BuilderItemId>,
    category: ItemCategory,
    name: Option<Ident<'db>>,
    public_path: Option<Symbol<'db>>,
    glob_uses: Vec<BuilderGlobUse<'db>>,
    direct_uses: FastIndexMap<Symbol<'db>, BuilderDirectUse<'db>>,
}

#[derive(SalsaValue)]
struct BuilderGlobUse<'db> {
    span: Span<'db>,
    visibility: BuilderVisibility<'db>,
    target: CachedPath<'db>,
}

#[derive(SalsaValue)]
struct BuilderDirectUse<'db> {
    name: Ident<'db>,
    visibility: BuilderVisibility<'db>,
    target: CachedPath<'db>,
    is_direct_child: bool,
}

#[derive(SalsaValue)]
enum CachedPath<'db> {
    Ignore,
    Unresolved(AstBarePath<'db>),
    Resolved(AnyItemId<'db>),
}

#[derive(Clone, SalsaValue)]
enum BuilderVisibility<'db> {
    Pub,
    PubInResolved(BuilderItemId),
    PubInUnresolved(AstBarePath<'db>),
}

impl<'db> BuilderModuleTree<'db> {
    pub fn new(s: &'db Session) -> Self {
        Self {
            session: s,
            items: IndexVec::from_iter([
                BuilderItem {
                    direct_parent: None,
                    category: ItemCategory::Module,
                    name: None,
                    public_path: None,
                    glob_uses: Vec::new(),
                    direct_uses: FastIndexMap::default(),
                },
                BuilderItem {
                    direct_parent: None,
                    category: ItemCategory::Module,
                    name: Some(Ident::new(Span::DUMMY, symbol!(s, "prelude"))),
                    public_path: None,
                    glob_uses: Vec::new(),
                    direct_uses: FastIndexMap::default(),
                },
            ]),
        }
    }

    pub fn session(&self) -> &'db Session {
        self.session
    }

    fn push_direct_use(&mut self, target: BuilderItemId, direct: BuilderDirectUse<'db>) {
        let s = self.session();
        let target_category = self.items[target].category;

        match self.items[target].direct_uses.entry(direct.name.text) {
            indexmap::map::Entry::Vacant(entry) => {
                entry.insert(direct);
            }
            indexmap::map::Entry::Occupied(entry) => {
                Diag::span_err(
                    direct.name.span,
                    format_args!(
                        "name `{}` used more than once in {}",
                        direct.name.text,
                        target_category.bare_what(s),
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
        parent: BuilderItemId,
        visibility: AstVisibility<'db>,
        category: ItemCategory,
        name: Ident<'db>,
    ) -> BuilderItemId {
        let child = self.items.push(BuilderItem {
            direct_parent: Some(parent),
            category,
            name: Some(name),
            public_path: None,
            glob_uses: Vec::new(),
            direct_uses: FastIndexMap::default(),
        });

        self.push_direct_use(
            parent,
            BuilderDirectUse {
                name,
                visibility: convert_visibility(parent, visibility),
                target: CachedPath::Resolved(AnyItemId::Local(child)),
                is_direct_child: true,
            },
        );

        child
    }

    pub fn push_unnamed_item(
        &mut self,
        parent: BuilderItemId,
        category: ItemCategory,
        name: Option<Ident<'db>>,
    ) -> BuilderItemId {
        self.items.push(BuilderItem {
            direct_parent: Some(parent),
            category,
            name,
            public_path: None,
            glob_uses: Vec::new(),
            direct_uses: FastIndexMap::default(),
        })
    }

    pub fn push_glob_use(
        &mut self,
        parent: BuilderItemId,
        visibility: AstVisibility<'db>,
        path: AstBarePath<'db>,
    ) {
        self.items[parent].glob_uses.push(BuilderGlobUse {
            span: path.span,
            visibility: convert_visibility(parent, visibility),
            target: CachedPath::Unresolved(path),
        });
    }

    pub fn push_glob_external_use(
        &mut self,
        parent: BuilderItemId,
        span: Span<'db>,
        visibility: AstVisibility<'db>,
        target: Obj<'db, Item<'db>>,
    ) {
        self.items[parent].glob_uses.push(BuilderGlobUse {
            span,
            visibility: convert_visibility(parent, visibility),
            target: CachedPath::Resolved(AnyItemId::Extern(target)),
        });
    }

    pub fn push_single_use(
        &mut self,
        parent: BuilderItemId,
        visibility: AstVisibility<'db>,
        name: Ident<'db>,
        path: AstBarePath<'db>,
    ) {
        self.push_direct_use(
            parent,
            BuilderDirectUse {
                name,
                visibility: convert_visibility(parent, visibility),
                target: CachedPath::Unresolved(path),
                is_direct_child: false,
            },
        )
    }

    pub fn push_single_external_use(
        &mut self,
        parent: BuilderItemId,
        visibility: AstVisibility<'db>,
        name: Ident<'db>,
        target: Obj<'db, Item<'db>>,
    ) {
        self.push_direct_use(
            parent,
            BuilderDirectUse {
                name,
                visibility: convert_visibility(parent, visibility),
                target: CachedPath::Resolved(AnyItemId::Extern(target)),
                is_direct_child: false,
            },
        )
    }

    pub fn freeze_and_check(
        mut self,
        krate: Obj<'db, Crate<'db>>,
    ) -> IndexVec<BuilderItemId, Obj<'db, Item<'db>>> {
        let s = self.session();

        // Determine public paths for each module.
        for item_id in self.items.indices() {
            match self.items[item_id].direct_parent {
                Some(parent) => {
                    let parent_name = self.items[parent].public_path.unwrap();

                    if let Some(own_name) = self.items[item_id].name {
                        if parent_name.as_str(s).is_empty() {
                            self.items[item_id].public_path = Some(own_name.text);
                        } else {
                            self.items[item_id].public_path =
                                Some(Symbol::new(s, &format!("{parent_name}::{}", own_name.text)));
                        }
                    } else {
                        self.items[item_id].public_path = Some(parent_name);
                    }
                }
                None => {
                    self.items[item_id].public_path = Some(symbol!(s, ""));
                }
            }
        }

        // Normalize all visibilities.
        for item_id in self.items.indices() {
            fn resolve_visibility<'db>(
                tree: &mut BuilderModuleTree<'db>,
                within: BuilderItemId,
                fetch: impl for<'a> Fn(&'a mut BuilderModuleTree<'db>) -> &'a mut BuilderVisibility<'db>,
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

                let Ok(target) = ModuleTreeVisibilityCx(tree).resolve_visibility_target(
                    BuilderItemId::ROOT,
                    within,
                    &path,
                ) else {
                    // (leave the visibility as `pub`)
                    return;
                };

                *fetch(tree) = BuilderVisibility::PubInResolved(target);
            }

            for use_idx in 0..self.items[item_id].direct_uses.len() {
                resolve_visibility(&mut self, item_id, |tree| {
                    &mut tree.items[item_id].direct_uses[use_idx].visibility
                });
            }

            for use_idx in 0..self.items[item_id].glob_uses.len() {
                resolve_visibility(&mut self, item_id, |tree| {
                    &mut tree.items[item_id].glob_uses[use_idx].visibility
                });
            }
        }

        // Resolve each item's use paths.
        let mut out_items = IndexVec::new();

        for item in &self.items {
            out_items.push(
                Item {
                    krate,
                    direct_parent: item.direct_parent.map(|idx| out_items[idx]),
                    category: item.category,
                    name: item.name,
                    path: item.public_path.unwrap(),
                    direct_uses: LateInit::uninit(),
                    glob_uses: LateInit::uninit(),
                    traits_in_scope: LateInit::uninit(),
                    attrs: LateInit::uninit(),
                    kind: LateInit::uninit(),
                }
                .alloc_obj(s),
            );
        }

        let wip_root = out_items[BuilderItemId::ROOT];

        for item_id in self.items.indices() {
            for use_idx in 0..self.items[item_id].direct_uses.len() {
                _ = ModuleTreeSolverCx {
                    builder: &mut self,
                    wip_root,
                }
                .stash_path(
                    item_id,
                    |tree| &mut tree.builder.items[item_id].direct_uses[use_idx].target,
                    None,
                );
            }

            for use_idx in 0..self.items[item_id].glob_uses.len() {
                _ = ModuleTreeSolverCx {
                    builder: &mut self,
                    wip_root,
                }
                .stash_path(
                    item_id,
                    |tree| &mut tree.builder.items[item_id].glob_uses[use_idx].target,
                    Some(ItemPurpose::GlobUseTarget),
                );
            }
        }

        // Create a graph of frozen items.
        for (idx, in_module) in self.items.iter().enumerate() {
            let direct_uses = in_module
                .direct_uses
                .iter()
                .filter_map(|(name, item)| {
                    Some((
                        *name,
                        DirectUse {
                            visibility: match item.visibility {
                                BuilderVisibility::Pub => Visibility::Pub,
                                BuilderVisibility::PubInResolved(module) => {
                                    Visibility::PubIn(out_items[module])
                                }
                                BuilderVisibility::PubInUnresolved(_) => unreachable!(),
                            },
                            target: match item.target {
                                CachedPath::Ignore => return None,
                                CachedPath::Unresolved(_) => unreachable!(),
                                CachedPath::Resolved(AnyItemId::Local(target)) => out_items[target],
                                CachedPath::Resolved(AnyItemId::Extern(target)) => target,
                            },
                            is_direct_child: item.is_direct_child,
                        },
                    ))
                })
                .collect();

            let glob_uses = in_module
                .glob_uses
                .iter()
                .filter_map(|item| {
                    Some(GlobUse {
                        span: item.span,
                        visibility: match item.visibility {
                            BuilderVisibility::Pub => Visibility::Pub,
                            BuilderVisibility::PubInResolved(target) => {
                                Visibility::PubIn(out_items[target])
                            }
                            BuilderVisibility::PubInUnresolved(_) => unreachable!(),
                        },
                        target: match item.target {
                            CachedPath::Ignore => return None,
                            CachedPath::Unresolved(_) => unreachable!(),
                            CachedPath::Resolved(AnyItemId::Local(target)) => out_items[target],
                            CachedPath::Resolved(AnyItemId::Extern(target)) => target,
                        },
                    })
                })
                .collect();

            LateInit::init(s, &out_items[idx].r(s).direct_uses, direct_uses);
            LateInit::init(s, &out_items[idx].r(s).glob_uses, glob_uses);
        }

        LateInit::init(s, &krate.r(s).root, out_items[BuilderItemId::ROOT]);
        LateInit::init(s, &krate.r(s).prelude, out_items[BuilderItemId::PRELUDE]);

        out_items
    }

    fn path(&self, prefix: Symbol<'db>, target: BuilderItemId) -> ItemPathFmt<'db> {
        ItemPathFmt {
            prefix,
            main_part: self.items[target].public_path.unwrap(),
        }
    }
}

fn convert_visibility<'db>(
    self_mod: BuilderItemId,
    ast: AstVisibility<'db>,
) -> BuilderVisibility<'db> {
    match ast.kind {
        AstVisibilityKind::Implicit | AstVisibilityKind::Priv => {
            BuilderVisibility::PubInResolved(self_mod)
        }
        AstVisibilityKind::Pub => BuilderVisibility::Pub,
        AstVisibilityKind::PubIn(path) => BuilderVisibility::PubInUnresolved(path),
    }
}

#[derive(Copy, Clone)]
struct ModuleTreeVisibilityCx<'db, 'a>(&'a BuilderModuleTree<'db>);

impl<'db> VisibilityResolver<'db> for ModuleTreeVisibilityCx<'db, '_> {}

impl<'db> PathResolver<'db> for ModuleTreeVisibilityCx<'db, '_> {
    type Item = BuilderItemId;

    fn session(&self) -> &'db Session {
        self.0.session()
    }

    fn categorize(&self, def: Self::Item) -> ItemCategory {
        self.0.items[def].category
    }

    fn direct_parent(&self, def: Self::Item) -> Option<Self::Item> {
        self.0.items[def].direct_parent
    }

    fn scope_prelude(&self, _def: Self::Item) -> Option<Self::Item> {
        Some(BuilderItemId::PRELUDE)
    }

    fn path(&self, def: Self::Item) -> ItemPathFmt<'db> {
        let s = self.session();
        self.0.path(symbol!(s, "crate"), def)
    }

    fn global_use_count(&mut self, _curr: Self::Item) -> u32 {
        0
    }

    fn global_use_span(&mut self, _curr: Self::Item, _use_idx: u32) -> Span<'db> {
        unreachable!()
    }

    fn global_use_target(
        &mut self,
        _vis_ctxt: Self::Item,
        _curr: Self::Item,
        _use_idx: u32,
    ) -> Result<Self::Item, StepLookupError> {
        unreachable!()
    }

    fn lookup_direct(
        &mut self,
        _vis_ctxt: Self::Item,
        curr: Self::Item,
        name: Symbol<'db>,
    ) -> Result<Self::Item, StepLookupError> {
        match self.0.items[curr].direct_uses[&name].target {
            CachedPath::Resolved(AnyItemId::Local(target)) => Ok(target),
            _ => Err(StepLookupError::NotFound),
        }
    }
}

struct ModuleTreeSolverCx<'db, 'a> {
    builder: &'a mut BuilderModuleTree<'db>,
    wip_root: Obj<'db, Item<'db>>,
}

impl<'db> PathResolver<'db> for ModuleTreeSolverCx<'db, '_> {
    type Item = AnyItemId<'db>;

    fn session(&self) -> &'db Session {
        self.builder.session()
    }

    fn categorize(&self, def: Self::Item) -> ItemCategory {
        match def {
            AnyItemId::Local(def) => self.builder.items[def].category,
            AnyItemId::Extern(def) => FrozenModuleResolver(&self.builder.session).categorize(def),
        }
    }

    fn direct_parent(&self, def: Self::Item) -> Option<Self::Item> {
        match def {
            AnyItemId::Local(def) => self.builder.items[def].direct_parent.map(AnyItemId::Local),
            AnyItemId::Extern(def) => FrozenModuleResolver(&self.builder.session)
                .direct_parent(def)
                .map(AnyItemId::Extern),
        }
    }

    fn scope_prelude(&self, def: Self::Item) -> Option<Self::Item> {
        match def {
            AnyItemId::Local(_) => Some(AnyItemId::Local(BuilderItemId::PRELUDE)),
            AnyItemId::Extern(def) => FrozenModuleResolver(&self.builder.session)
                .scope_prelude(def)
                .map(AnyItemId::Extern),
        }
    }

    fn path(&self, def: Self::Item) -> ItemPathFmt<'db> {
        let s = self.session();

        match def {
            AnyItemId::Local(def) => self.builder.path(symbol!(s, "crate"), def),
            AnyItemId::Extern(def) => FrozenModuleResolver(&self.builder.session).path(def),
        }
    }

    fn global_use_count(&mut self, curr: Self::Item) -> u32 {
        match curr {
            AnyItemId::Local(curr) => self.builder.items[curr].glob_uses.len() as u32,
            AnyItemId::Extern(curr) => {
                FrozenModuleResolver(&self.builder.session).global_use_count(curr)
            }
        }
    }

    fn global_use_span(&mut self, curr: Self::Item, use_idx: u32) -> Span<'db> {
        match curr {
            AnyItemId::Local(curr) => self.builder.items[curr].glob_uses[use_idx as usize].span,
            AnyItemId::Extern(curr) => {
                FrozenModuleResolver(&self.builder.session).global_use_span(curr, use_idx)
            }
        }
    }

    fn global_use_target(
        &mut self,
        vis_ctxt: Self::Item,
        curr: Self::Item,
        use_idx: u32,
    ) -> Result<Self::Item, StepLookupError> {
        let curr = match curr {
            AnyItemId::Local(curr) => curr,
            AnyItemId::Extern(curr) => {
                return FrozenModuleResolver(&self.builder.session)
                    .global_use_target(self.wip_root, curr, use_idx)
                    .map(AnyItemId::Extern);
            }
        };

        let glob = &self.builder.items[curr].glob_uses[use_idx as usize];

        match glob.visibility {
            BuilderVisibility::Pub => {
                // (fallthrough)
            }
            BuilderVisibility::PubInResolved(within) => {
                if !self.is_descendant(vis_ctxt, AnyItemId::Local(within)) {
                    return Err(StepLookupError::NotVisible);
                }
            }
            BuilderVisibility::PubInUnresolved(_) => unreachable!(),
        }

        let Some(target) = self.stash_path(
            curr,
            |tree| &mut tree.builder.items[curr].glob_uses[use_idx as usize].target,
            Some(ItemPurpose::GlobUseTarget),
        ) else {
            return Err(StepLookupError::NotFound);
        };

        Ok(target)
    }

    fn lookup_direct(
        &mut self,
        vis_ctxt: Self::Item,
        curr: Self::Item,
        name: Symbol<'db>,
    ) -> Result<Self::Item, StepLookupError> {
        let curr = match curr {
            AnyItemId::Local(curr) => curr,
            AnyItemId::Extern(curr) => {
                return FrozenModuleResolver(&self.builder.session)
                    .lookup_direct(self.wip_root, curr, name)
                    .map(AnyItemId::Extern);
            }
        };

        let Some(target_idx) = self.builder.items[curr].direct_uses.get_index_of(&name) else {
            return Err(StepLookupError::NotFound);
        };

        let target = &self.builder.items[curr].direct_uses[target_idx];

        match target.visibility {
            BuilderVisibility::Pub => {
                // (fallthrough)
            }
            BuilderVisibility::PubInResolved(within) => {
                if !self.is_descendant(vis_ctxt, AnyItemId::Local(within)) {
                    return Err(StepLookupError::NotVisible);
                }
            }
            BuilderVisibility::PubInUnresolved(_) => unreachable!(),
        }

        let target = self.stash_path(
            curr,
            |tree| &mut tree.builder.items[curr].direct_uses[target_idx].target,
            None,
        );

        match target {
            Some(target) => Ok(target),
            None => Err(StepLookupError::NotFound),
        }
    }
}

impl<'db> ModuleTreeSolverCx<'db, '_> {
    fn stash_path(
        &mut self,
        path_owner: BuilderItemId,
        fetch: impl Fn(&mut Self) -> &mut CachedPath<'db>,
        for_use: Option<ItemPurpose>,
    ) -> Option<AnyItemId<'db>> {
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

        let Ok(target) = self.resolve_bare_path_for_purpose(
            AnyItemId::Local(BuilderItemId::ROOT),
            AnyItemId::Local(path_owner),
            &path,
            for_use,
        ) else {
            // (leave the path as `Ignore`)
            return None;
        };

        *fetch(self) = CachedPath::Resolved(target);

        Some(target)
    }
}
