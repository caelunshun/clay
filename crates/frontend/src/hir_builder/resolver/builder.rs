use crate::{
    base::{Diag, HardDiag, LeafDiag, Span, Symbol},
    bool_enum,
    hir_builder::resolver::{
        BaseModuleTree, FrozenModuleTree, NeverModuleTree, PathModuleTree,
        PreferredPathFormatChain, VisibilityModuleTree,
    },
    syntax::{
        ast::{AstBarePath, AstVisibility, AstVisibilityKind, Ident},
        defs2::{
            BuilderDefId, CrateId, CrateInfo, DefId, DefIdDisamb, DefLink, DefSingleChild,
            DefSingleChildKind, Visibility,
        },
    },
    utils::iter::{CxIterEither, CxIterator, IterIgnoreContextExt as _, cx_iter_fn},
};
use balsa::{LateInit, Session};
use clay_core::FastIndexMap;
use index_vec::{IndexSlice, IndexVec};
use salsa::AsId as _;
use std::mem;

// === ModuleTreeBuilder === //

#[derive(Clone)]
pub enum BuilderVisibility {
    Pub,
    PubInResolved(BuilderDefId),
    PubInUnresolved(AstBarePath),
}

impl BuilderVisibility {
    pub fn from_ast(self_mod: BuilderDefId, ast: AstVisibility) -> Self {
        match ast.kind {
            AstVisibilityKind::Implicit | AstVisibilityKind::Priv => {
                BuilderVisibility::PubInResolved(self_mod)
            }
            AstVisibilityKind::Pub => BuilderVisibility::Pub,
            AstVisibilityKind::PubIn(path) => BuilderVisibility::PubInUnresolved(path),
        }
    }

    pub fn unwrap_resolved(&self) -> Visibility<BuilderDefId> {
        match *self {
            BuilderVisibility::Pub => Visibility::Pub,
            BuilderVisibility::PubInResolved(target) => Visibility::PubIn(target),
            BuilderVisibility::PubInUnresolved(_) => unreachable!(),
        }
    }
}

pub struct ModuleTreeBuilder<'sess> {
    session: &'sess Session,
    crate_descriptor: CrateInfo,
    definitions: IndexVec<BuilderDefId, BuilderDef>,
}

struct BuilderDef {
    parent: Option<BuilderDefId>,
    public_path_parent: Option<BuilderDefId>,
    span: Span,
    disamb: DefIdDisamb,
    single_children: FastIndexMap<Symbol, BuilderSingleChild>,
    glob_children: Vec<BuilderGlobChild>,
}

struct BuilderSingleChild {
    name: Ident,
    visibility: BuilderVisibility,
    target: CachedPath,
    kind: DefSingleChildKind,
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

impl CachedPath {
    fn unwrap_resolved(&self) -> Option<AnyDefId> {
        match *self {
            CachedPath::Ignore => None,
            CachedPath::Resolved(def_id) => Some(def_id),
            CachedPath::Unresolved(_) => unreachable!(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
enum AnyDefId {
    Local(BuilderDefId),
    Extern(DefId),
}

impl AnyDefId {
    pub fn as_frozen(self, mapping: &IndexSlice<BuilderDefId, [DefId]>) -> DefId {
        match self {
            AnyDefId::Local(builder_id) => mapping[builder_id],
            AnyDefId::Extern(frozen) => frozen,
        }
    }
}

impl<'sess> ModuleTreeBuilder<'sess> {
    pub fn new(s: &'sess Session, crate_descriptor: CrateInfo) -> Self {
        Self {
            session: s,
            crate_descriptor,
            definitions: IndexVec::from_iter([
                BuilderDef {
                    parent: None,
                    span: Span::DUMMY,
                    disamb: DefIdDisamb::ModuleRoot,
                    public_path_parent: None,
                    glob_children: Vec::new(),
                    single_children: FastIndexMap::default(),
                },
                BuilderDef {
                    parent: None,
                    span: Span::DUMMY,
                    disamb: DefIdDisamb::PreludeRoot,
                    public_path_parent: None,
                    glob_children: Vec::new(),
                    single_children: FastIndexMap::default(),
                },
            ]),
        }
    }

    pub fn session(&self) -> &'sess Session {
        self.session
    }

    pub fn push_child(
        &mut self,
        parent: BuilderDefId,
        span: Span,
        push_with_visibility: Option<BuilderVisibility>,
        disamb: DefIdDisamb,
    ) -> BuilderDefId {
        let child = self.definitions.push(BuilderDef {
            parent: Some(parent),
            span,
            disamb,
            public_path_parent: None, // (dummy)
            glob_children: Vec::new(),
            single_children: FastIndexMap::default(),
        });

        if let Some(visibility) = push_with_visibility
            && let Some(name) = disamb.name()
        {
            self.push_single_child(
                parent,
                BuilderSingleChild {
                    name: Ident::new(span, name),
                    visibility,
                    target: CachedPath::Resolved(AnyDefId::Local(child)),
                    kind: DefSingleChildKind::Owned,
                },
            );
        }

        child
    }

    fn push_single_child(&mut self, target: BuilderDefId, direct: BuilderSingleChild) {
        let target_kind = self.definitions[target].disamb.kind();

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
                        target_kind.bare_what(),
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
        self.push_single_child(
            parent,
            BuilderSingleChild {
                name,
                visibility: BuilderVisibility::from_ast(parent, visibility),
                target: CachedPath::Unresolved(path),
                kind: DefSingleChildKind::Use,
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
        self.push_single_child(
            parent,
            BuilderSingleChild {
                name,
                visibility: BuilderVisibility::from_ast(parent, visibility),
                target: CachedPath::Resolved(AnyDefId::Extern(target)),
                kind: DefSingleChildKind::Use,
            },
        )
    }

    pub fn finish(mut self) -> CrateId {
        let s = self.session;
        let db = s.db();

        // Resolve visibilities.
        for def_id in self.definitions.indices() {
            fn resolve_visibility(
                builder: &mut ModuleTreeBuilder,
                within: BuilderDefId,
                fetch: impl for<'a> Fn(&'a mut ModuleTreeBuilder<'_>) -> &'a mut BuilderVisibility,
            ) {
                let vis = fetch(builder);

                if !matches!(vis, BuilderVisibility::PubInUnresolved(_)) {
                    return;
                }

                let BuilderVisibility::PubInUnresolved(path) =
                    mem::replace(vis, BuilderVisibility::Pub)
                else {
                    return;
                };

                let target = match ModuleTreeVisibilityCx(builder)
                    .resolve_visibility(within, path.parts.iter().copied())
                {
                    Ok(target) => target,
                    Err(err) => {
                        err.to_diag(&mut ModuleTreeVisibilityCx(builder)).emit();

                        // (leave the visibility as `pub`)
                        return;
                    }
                };

                *fetch(builder) = BuilderVisibility::PubInResolved(target);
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

        // Determine public paths for each item.
        // TODO

        // Create the entire frozen graph
        let mut frozen_def_map = IndexVec::<BuilderDefId, DefId>::new();

        let krate = CrateId::new(
            db,
            self.crate_descriptor,
            LateInit::uninit(),
            LateInit::uninit(),
            LateInit::uninit(),
        );

        for builder_def in &self.definitions {
            let frozen_def = DefId::new(
                db,
                krate,
                builder_def.parent.map(|idx| frozen_def_map[idx.index()]),
                builder_def.disamb,
                builder_def
                    .public_path_parent
                    .map(|idx| frozen_def_map[idx.index()]),
                LateInit::uninit(),
                LateInit::uninit(),
                LateInit::uninit(),
            );

            LateInit::init(
                frozen_def.span(db),
                builder_def
                    .span
                    .durable(frozen_def.as_id().as_bits())
                    .erased(),
            );

            frozen_def_map.push(frozen_def);
        }

        for (builder_def, frozen_def) in self.definitions.iter().zip(frozen_def_map.iter().copied())
        {
            LateInit::init(
                frozen_def.single_children(db),
                builder_def
                    .single_children
                    .iter()
                    .filter_map(|(&name, child)| {
                        let span = child
                            .name
                            .span
                            .durable(frozen_def.as_id().as_bits())
                            .erased();
                        let target = child.target.unwrap_resolved()?.as_frozen(&frozen_def_map);
                        let visibility = child
                            .visibility
                            .unwrap_resolved()
                            .map_target(|target| frozen_def_map[target]);

                        Some((
                            name,
                            DefSingleChild {
                                kind: child.kind,
                                link: DefLink {
                                    span,
                                    target,
                                    visibility,
                                },
                            },
                        ))
                    })
                    .collect::<FastIndexMap<Symbol, DefSingleChild<DefId>>>(),
            );

            LateInit::init(
                frozen_def.glob_children(db),
                builder_def
                    .glob_children
                    .iter()
                    .filter_map(|child| {
                        let span = child.span.durable(frozen_def.as_id().as_bits()).erased();
                        let target = child.target.unwrap_resolved()?.as_frozen(&frozen_def_map);
                        let visibility = child
                            .visibility
                            .unwrap_resolved()
                            .map_target(|target| frozen_def_map[target]);

                        Some(DefLink {
                            span,
                            target,
                            visibility,
                        })
                    })
                    .collect::<Vec<DefLink<DefId>>>(),
            );
        }

        LateInit::init(&krate.root(db), frozen_def_map[BuilderDefId::ROOT.index()]);
        LateInit::init(
            &krate.prelude(db),
            frozen_def_map[BuilderDefId::PRELUDE.index()],
        );
        LateInit::init(&krate.all_def_ids(db), frozen_def_map);

        krate
    }
}

// === ModuleTreeVisibilityCx === //

#[derive(Copy, Clone)]
struct ModuleTreeVisibilityCx<'a>(&'a ModuleTreeBuilder<'a>);

impl BaseModuleTree for ModuleTreeVisibilityCx<'_> {
    type Def = BuilderDefId;

    fn disamb(&self, def: Self::Def) -> DefIdDisamb {
        self.0.definitions[def].disamb
    }

    fn direct_parent(&self, def: Self::Def) -> Option<Self::Def> {
        self.0.definitions[def].parent
    }

    fn krate_root(&self, _def: Self::Def) -> Self::Def {
        BuilderDefId::ROOT
    }

    fn prelude_root(&self, _def: Self::Def) -> Self::Def {
        BuilderDefId::PRELUDE
    }

    fn krate_info_for_printing(&self, _def: Self::Def) -> CrateInfo {
        self.0.crate_descriptor
    }

    fn parent_for_printing(
        &self,
        def: Self::Def,
        _chain: PreferredPathFormatChain,
    ) -> Option<Self::Def> {
        self.direct_parent(def)
    }

    fn verbose_suffix_for_printing(
        &self,
        f: &mut std::fmt::Formatter<'_>,
        def: Self::Def,
    ) -> std::fmt::Result {
        write!(f, "L{}", def.index())
    }

    fn as_path_tree_for_printing(&mut self) -> Option<&mut impl PathModuleTree<Def = Self::Def>> {
        None::<&mut NeverModuleTree<_>>
    }
}

impl VisibilityModuleTree for ModuleTreeVisibilityCx<'_> {
    fn direct_module_child(&mut self, def: Self::Def, name: Symbol) -> Option<Self::Def> {
        self.0.definitions[def]
            .single_children
            .get(&name)
            .filter(|node| node.kind == DefSingleChildKind::Owned)
            .map(|node| match node.target {
                CachedPath::Resolved(AnyDefId::Local(child)) => child,
                _ => unreachable!(),
            })
    }
}

// === ModuleTreeSolverCx === //

struct ModuleTreeSolverCx<'a, 'b>(&'a mut ModuleTreeBuilder<'b>);

impl BaseModuleTree for ModuleTreeSolverCx<'_, '_> {
    type Def = AnyDefId;

    fn disamb(&self, def: Self::Def) -> DefIdDisamb {
        match def {
            AnyDefId::Local(def) => self.0.definitions[def].disamb,
            AnyDefId::Extern(def) => FrozenModuleTree(self.0.session).disamb(def),
        }
    }

    fn direct_parent(&self, def: Self::Def) -> Option<Self::Def> {
        match def {
            AnyDefId::Local(def) => self.0.definitions[def].parent.map(AnyDefId::Local),
            AnyDefId::Extern(def) => FrozenModuleTree(self.0.session)
                .direct_parent(def)
                .map(AnyDefId::Extern),
        }
    }

    fn krate_root(&self, def: Self::Def) -> Self::Def {
        match def {
            AnyDefId::Local(_) => AnyDefId::Local(BuilderDefId::ROOT),
            AnyDefId::Extern(def) => {
                AnyDefId::Extern(FrozenModuleTree(self.0.session).krate_root(def))
            }
        }
    }

    fn prelude_root(&self, def: Self::Def) -> Self::Def {
        match def {
            AnyDefId::Local(_) => AnyDefId::Local(BuilderDefId::PRELUDE),
            AnyDefId::Extern(def) => {
                AnyDefId::Extern(FrozenModuleTree(self.0.session).prelude_root(def))
            }
        }
    }

    fn krate_info_for_printing(&self, def: Self::Def) -> CrateInfo {
        match def {
            AnyDefId::Local(_) => self.0.crate_descriptor,
            AnyDefId::Extern(def) => FrozenModuleTree(self.0.session).krate_info_for_printing(def),
        }
    }

    fn parent_for_printing(
        &self,
        def: Self::Def,
        _chain: PreferredPathFormatChain,
    ) -> Option<Self::Def> {
        // `PublicPath` parents are not resolved at this step.
        self.direct_parent(def)
    }

    fn verbose_suffix_for_printing(
        &self,
        f: &mut std::fmt::Formatter<'_>,
        def: Self::Def,
    ) -> std::fmt::Result {
        match def {
            AnyDefId::Local(def) => {
                write!(f, "L{}", def.index())
            }
            AnyDefId::Extern(def) => {
                FrozenModuleTree(self.0.session).verbose_suffix_for_printing(f, def)
            }
        }
    }

    fn as_path_tree_for_printing(&mut self) -> Option<&mut impl PathModuleTree<Def = Self::Def>> {
        Some(self)
    }
}

impl<'a, 'b> PathModuleTree for ModuleTreeSolverCx<'a, 'b> {
    fn single_child(&mut self, def: Self::Def, name: Symbol) -> Option<DefSingleChild<Self::Def>> {
        match def {
            AnyDefId::Local(def) => {
                let idx = self.0.definitions[def]
                    .single_children
                    .get_index_of(&name)?;

                self.resolve_local_single_child(def, idx)
            }
            AnyDefId::Extern(def) => {
                return FrozenModuleTree(self.0.session)
                    .single_child(def, name)
                    .map(|res| res.map_target(AnyDefId::Extern));
            }
        }
    }

    fn single_children(
        &mut self,
        def: Self::Def,
    ) -> impl CxIterator<Self, Item = (Symbol, DefSingleChild<Self::Def>)> + use<'a, 'b> {
        match def {
            AnyDefId::Local(def) => {
                let mut iter = (0..self.0.definitions[def].single_children.len()).into_iter();

                CxIterEither::Left(cx_iter_fn(move |tree: &mut Self| {
                    loop {
                        let idx = iter.next()?;

                        if let Some(res) = tree.resolve_local_single_child(def, idx) {
                            let name = tree.0.definitions[def].single_children[idx].name.text;

                            break Some((name, res));
                        }
                    }
                }))
            }
            AnyDefId::Extern(def) => CxIterEither::Right(
                FrozenModuleTree(self.0.session)
                    .single_children_iter(def)
                    .map(|(name, res)| (name, res.map_target(AnyDefId::Extern)))
                    .ignore_context(),
            ),
        }
    }

    fn glob_children(
        &mut self,
        def: Self::Def,
    ) -> impl CxIterator<Self, Item = DefLink<Self::Def>> + use<'a, 'b> {
        match def {
            AnyDefId::Local(def) => {
                let mut iter = (0..self.0.definitions[def].glob_children.len()).into_iter();

                CxIterEither::Left(cx_iter_fn(move |tree: &mut Self| {
                    loop {
                        let idx = iter.next()?;

                        if let Some(res) = tree.resolve_local_glob_child(def, idx) {
                            break Some(res);
                        }
                    }
                }))
            }
            AnyDefId::Extern(def) => CxIterEither::Right(
                FrozenModuleTree(self.0.session)
                    .glob_children_iter(def)
                    .map(|res| res.map_target(AnyDefId::Extern))
                    .ignore_context(),
            ),
        }
    }
}

bool_enum! {
    enum StashPathForGlobUse {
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
                    err.to_diag(self).emit();

                    // (leave the path as `Ignore`)
                    return None;
                }
            };

        if for_glob_use.is_truthy() {
            if target == AnyDefId::Local(path_owner) {
                HardDiag::span_err(
                    path.span,
                    format_args!(
                        "cannot glob-import {} into itself",
                        self.kind(target).a_what(),
                    ),
                )
                .emit();

                // (leave the path as `Ignore`)
                return None;
            }

            if let kind = self.disamb(target).kind()
                && !kind.can_be_glob_imported()
            {
                HardDiag::span_err(
                    path.span,
                    format_args!("cannot glob-import {}", self.kind(target).a_what()),
                )
                .emit();

                // (leave the path as `Ignore`)
                return None;
            }
        }

        *fetch(self) = CachedPath::Resolved(target);

        Some(target)
    }

    fn resolve_local_single_child(
        &mut self,
        def: BuilderDefId,
        idx: usize,
    ) -> Option<DefSingleChild<AnyDefId>> {
        let single_child = &self.0.definitions[def].single_children[idx];

        let kind = single_child.kind;
        let span = single_child.name.span;
        let visibility = single_child
            .visibility
            .unwrap_resolved()
            .map_target(AnyDefId::Local);

        let target = self.resolve_and_cache_path(
            def,
            |tree| &mut tree.0.definitions[def].single_children[idx].target,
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

    fn resolve_local_glob_child(
        &mut self,
        def: BuilderDefId,
        idx: usize,
    ) -> Option<DefLink<AnyDefId>> {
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
