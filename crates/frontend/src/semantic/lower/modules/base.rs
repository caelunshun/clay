use crate::{
    base::{Diag, ErrorGuaranteed, HasSpan as _, LeafDiag, Span, Symbol},
    bool_enum,
    parse::ast::{AstBarePath, AstPathPart, AstPathPartKind, AstPathPartKw},
    symbol,
    utils::mem::Handle,
};
use balsa::Session;
use clay_core::FastHashSet;
use salsa::SalsaValue;
use smallvec::SmallVec;
use std::fmt;

// === ItemCategory === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum ItemPurpose {
    VisibilityTarget,
    GlobUseTarget,
}

impl ItemPurpose {
    pub fn as_a_what<'db>(self, s: &'db Session) -> Symbol<'db> {
        match self {
            ItemPurpose::VisibilityTarget => symbol!(s, "a visibility target"),
            ItemPurpose::GlobUseTarget => symbol!(s, "a glob-use target"),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum ItemCategory {
    Module,
    Impl,
    Trait,
    Struct,
    Enum,
    EnumVariant,
    Fn,
    TypeAlias,
}

impl ItemCategory {
    pub fn bare_what<'db>(self, s: &'db Session) -> Symbol<'db> {
        match self {
            ItemCategory::Module => symbol!(s, "module"),
            ItemCategory::Impl => symbol!(s, "impl"),
            ItemCategory::Trait => symbol!(s, "trait"),
            ItemCategory::Struct => symbol!(s, "struct"),
            ItemCategory::Enum => symbol!(s, "enum"),
            ItemCategory::EnumVariant => symbol!(s, "enum variant"),
            ItemCategory::Fn => symbol!(s, "function"),
            ItemCategory::TypeAlias => symbol!(s, "type"),
        }
    }

    pub fn a_what<'db>(self, s: &'db Session) -> Symbol<'db> {
        match self {
            ItemCategory::Module => symbol!(s, "a module"),
            ItemCategory::Impl => symbol!(s, "an impl"),
            ItemCategory::Trait => symbol!(s, "a trait"),
            ItemCategory::Struct => symbol!(s, "a struct"),
            ItemCategory::Enum => symbol!(s, "an enum"),
            ItemCategory::EnumVariant => symbol!(s, "an enum variant"),
            ItemCategory::Fn => symbol!(s, "a function"),
            ItemCategory::TypeAlias => symbol!(s, "a type"),
        }
    }

    pub fn is_valid_for_purpose(self, purpose: ItemPurpose) -> bool {
        match purpose {
            ItemPurpose::VisibilityTarget => match self {
                ItemCategory::Module => true,
                ItemCategory::Impl
                | ItemCategory::Trait
                | ItemCategory::Struct
                | ItemCategory::Enum
                | ItemCategory::EnumVariant
                | ItemCategory::Fn
                | ItemCategory::TypeAlias => false,
            },
            ItemPurpose::GlobUseTarget => match self {
                ItemCategory::Module | ItemCategory::Enum => true,
                ItemCategory::Impl
                | ItemCategory::Trait
                | ItemCategory::Struct
                | ItemCategory::EnumVariant
                | ItemCategory::Fn
                | ItemCategory::TypeAlias => false,
            },
        }
    }

    pub fn is_valid_for_kw_traversal(self) -> bool {
        match self {
            ItemCategory::Module => true,
            ItemCategory::Impl
            | ItemCategory::Trait
            | ItemCategory::Struct
            | ItemCategory::Enum
            | ItemCategory::EnumVariant
            | ItemCategory::Fn
            | ItemCategory::TypeAlias => false,
        }
    }

    pub fn implicitly_includes_parent(self) -> bool {
        match self {
            ItemCategory::Module => false,
            ItemCategory::Impl
            | ItemCategory::Trait
            | ItemCategory::Struct
            | ItemCategory::Enum
            | ItemCategory::EnumVariant
            | ItemCategory::Fn
            | ItemCategory::TypeAlias => true,
        }
    }
}

// === Resolver === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum StepLookupError {
    NotFound,
    NotVisible,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum StepResolveError<'db, T> {
    CannotSuperInRoot,
    CannotKeywordOnNonModule(AstPathPartKw),
    DeniedVisibility,
    Ambiguous([(T, Span<'db>); 2]),
    NotFound,
}

impl<'db, T: Handle> StepResolveError<'db, T> {
    #[must_use]
    pub fn bind(self, curr: T, part: AstPathPart<'db>) -> PathResolveError<'db, T> {
        PathResolveError {
            error: self,
            curr,
            part,
        }
    }

    pub fn emit(
        self,
        resolver: &(impl ?Sized + PathResolver<'db, Item = T>),
        curr: T,
        part: AstPathPart<'db>,
    ) -> ErrorGuaranteed {
        let s = resolver.session();

        match self {
            StepResolveError::CannotSuperInRoot => {
                Diag::span_err(part.span(s), "`super` cannot apply to crate root").emit()
            }
            StepResolveError::CannotKeywordOnNonModule(kw) => Diag::span_err(
                part.span(s),
                format_args!(
                    "`{}` can only be applied to a module, not {}",
                    kw.kw().str(),
                    resolver.categorize(curr).a_what(s)
                ),
            )
            .emit(),
            StepResolveError::DeniedVisibility => {
                Diag::span_err(part.span(s), "item is not visible to the current module").emit()
            }
            StepResolveError::Ambiguous(conflicts) => {
                let [(first, first_span), (other, other_span)] = conflicts;

                Diag::span_err(
                    part.span(s),
                    format_args!("resolutions for `{}` are ambiguous", part.raw().text),
                )
                .child(LeafDiag::span_note(
                    first_span,
                    format_args!("first glob import resolves to `{}`", resolver.path(first)),
                ))
                .child(LeafDiag::span_note(
                    other_span,
                    format_args!("second glob import resolves to `{}`", resolver.path(other)),
                ))
                .emit()
            }
            StepResolveError::NotFound => Diag::span_err(
                part.span(s),
                format_args!(
                    "`{}` not found in `{}`",
                    part.raw().text,
                    resolver.path(curr),
                ),
            )
            .emit(),
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct PathResolveError<'db, T: Handle> {
    pub error: StepResolveError<'db, T>,
    pub curr: T,
    pub part: AstPathPart<'db>,
}

impl<'db, T: Handle> PathResolveError<'db, T> {
    pub fn emit(self, resolver: &(impl ?Sized + PathResolver<'db, Item = T>)) -> ErrorGuaranteed {
        self.error.emit(resolver, self.curr, self.part)
    }
}

#[derive(Copy, Clone, SalsaValue)]
pub struct ItemPathFmt<'db> {
    pub prefix: Symbol<'db>,
    pub main_part: Symbol<'db>,
}

impl<'db> fmt::Display for ItemPathFmt<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|s| {
            f.write_str(self.prefix.text(s))?;

            let main_part = self.main_part.text(s);
            if !main_part.is_empty() {
                f.write_str("::")?;
                f.write_str(main_part)?;
            }

            Ok(())
        })
    }
}

bool_enum! {
    pub enum IsSearchRoot {
        true => Yes;
        false => No;
    }
}

pub trait PathResolver<'db> {
    type Item: Handle;

    fn session(&self) -> &'db Session;

    fn categorize(&self, def: Self::Item) -> ItemCategory;

    fn direct_parent(&self, def: Self::Item) -> Option<Self::Item>;

    fn scope_prelude(&self, def: Self::Item) -> Option<Self::Item>;

    fn path(&self, def: Self::Item) -> ItemPathFmt<'db>;

    fn global_use_count(&mut self, curr: Self::Item) -> u32;

    fn global_use_span(&mut self, curr: Self::Item, use_idx: u32) -> Span<'db>;

    fn global_use_target(
        &mut self,
        vis_ctxt: Self::Item,
        curr: Self::Item,
        use_idx: u32,
    ) -> Result<Self::Item, StepLookupError>;

    fn lookup_direct(
        &mut self,
        vis_ctxt: Self::Item,
        curr: Self::Item,
        name: Symbol<'db>,
    ) -> Result<Self::Item, StepLookupError>;

    fn is_descendant(&self, mut descendant: Self::Item, ancestor: Self::Item) -> bool {
        loop {
            if descendant == ancestor {
                return true;
            }

            let Some(parent) = self.direct_parent(descendant) else {
                return false;
            };

            descendant = parent;
        }
    }

    fn module_root(&self, mut def: Self::Item) -> Self::Item {
        loop {
            if !self.categorize(def).implicitly_includes_parent() {
                break;
            }

            let Some(parent) = self.direct_parent(def) else {
                break;
            };

            def = parent;
        }

        def
    }

    fn module_parent(&self, def: Self::Item) -> Option<Self::Item> {
        let def = self.module_root(def);
        self.direct_parent(def)
    }

    fn root_search_modules(&self, mut def: Self::Item) -> SmallVec<[Self::Item; 3]> {
        let mut collector = SmallVec::new();

        loop {
            collector.push(def);

            if !self.categorize(def).implicitly_includes_parent() {
                break;
            }

            let Some(parent) = self.direct_parent(def) else {
                break;
            };

            def = parent;
        }

        if let Some(prelude) = self.scope_prelude(def) {
            collector.push(prelude);
        }

        collector
    }

    fn resolve_step_maybe_root(
        &mut self,
        is_root: &mut IsSearchRoot,
        local_crate_root: Self::Item,
        vis_ctxt: Self::Item,
        finger: Self::Item,
        part: AstPathPart<'db>,
    ) -> Result<Self::Item, StepResolveError<'db, Self::Item>> {
        if is_root.is_truthy() {
            *is_root = IsSearchRoot::No;

            for finger in self.root_search_modules(finger) {
                match self.resolve_step_direct(local_crate_root, vis_ctxt, finger, part) {
                    Err(StepResolveError::NotFound) => {}
                    res @ (Ok(_) | Err(_)) => return res,
                }
            }

            Err(StepResolveError::NotFound)
        } else {
            self.resolve_step_direct(local_crate_root, vis_ctxt, finger, part)
        }
    }

    fn resolve_step_direct(
        &mut self,
        local_crate_root: Self::Item,
        vis_ctxt: Self::Item,
        finger: Self::Item,
        part: AstPathPart<'db>,
    ) -> Result<Self::Item, StepResolveError<'db, Self::Item>> {
        resolve_step_inner(
            self,
            local_crate_root,
            vis_ctxt,
            finger,
            part,
            &mut FastHashSet::default(),
        )
    }

    fn try_resolve_bare_path(
        &mut self,
        local_crate_root: Self::Item,
        origin: Self::Item,
        path: &AstBarePath<'db>,
    ) -> Result<Self::Item, PathResolveError<'db, Self::Item>> {
        let mut finger = origin;

        let mut is_root = IsSearchRoot::Yes;

        for &part in path.parts.iter() {
            match self.resolve_step_maybe_root(&mut is_root, local_crate_root, origin, finger, part)
            {
                Ok(next) => {
                    finger = next;
                }
                Err(err) => return Err(err.bind(finger, part)),
            }
        }

        Ok(finger)
    }

    fn resolve_bare_path(
        &mut self,
        local_crate_root: Self::Item,
        origin: Self::Item,
        path: &AstBarePath<'db>,
    ) -> Result<Self::Item, ErrorGuaranteed> {
        self.try_resolve_bare_path(local_crate_root, origin, path)
            .map_err(|err| err.emit(self))
    }

    fn resolve_bare_path_for_purpose(
        &mut self,
        local_crate_root: Self::Item,
        origin: Self::Item,
        path: &AstBarePath<'db>,
        purpose: Option<ItemPurpose>,
    ) -> Result<Self::Item, ErrorGuaranteed> {
        let s = self.session();
        let target = self.resolve_bare_path(local_crate_root, origin, path)?;
        let category = self.categorize(target);

        if let Some(purpose) = purpose
            && !category.is_valid_for_purpose(purpose)
        {
            return Err(Diag::span_err(
                path.span,
                format_args!(
                    "{} cannot be used as {}",
                    category.bare_what(s),
                    purpose.as_a_what(s)
                ),
            )
            .emit());
        }

        Ok(target)
    }
}

pub trait VisibilityResolver<'db>: PathResolver<'db> {
    fn resolve_visibility_target(
        &mut self,
        local_crate_root: Self::Item,
        origin: Self::Item,
        path: &AstBarePath<'db>,
    ) -> Result<Self::Item, ErrorGuaranteed> {
        let target = self.resolve_bare_path_for_purpose(
            local_crate_root,
            origin,
            path,
            Some(ItemPurpose::VisibilityTarget),
        )?;

        if !self.is_descendant(origin, target) {
            return Err(Diag::span_err(
                path.span,
                format_args!(
                    "`{}` is not an ancestor of the current module (`{}`)",
                    self.path(target),
                    self.path(origin),
                ),
            )
            .emit());
        }

        Ok(target)
    }
}

fn resolve_step_inner<'db, R>(
    resolver: &mut R,
    local_crate_root: R::Item,
    vis_ctxt: R::Item,
    finger: R::Item,
    part: AstPathPart<'db>,
    reentrant_glob_lookups: &mut FastHashSet<R::Item>,
) -> Result<R::Item, StepResolveError<'db, R::Item>>
where
    R: ?Sized + PathResolver<'db>,
{
    // Handle special path parts.
    let part = match part.kind() {
        AstPathPartKind::Keyword(_, kw) => {
            if !resolver.categorize(finger).is_valid_for_kw_traversal() {
                return Err(StepResolveError::CannotKeywordOnNonModule(kw));
            }

            match kw {
                AstPathPartKw::Self_ => {
                    return Ok(finger);
                }
                AstPathPartKw::Crate => {
                    return Ok(local_crate_root);
                }
                AstPathPartKw::Super => {
                    let Some(parent) = resolver.direct_parent(finger) else {
                        return Err(StepResolveError::CannotSuperInRoot);
                    };

                    return Ok(parent);
                }
            }
        }
        AstPathPartKind::Regular(ident) => ident,
    };

    // Attempt to resolve a direct link.
    match resolver.lookup_direct(vis_ctxt, finger, part.text) {
        Ok(link) => {
            return Ok(link);
        }
        Err(StepLookupError::NotVisible) => {
            return Err(StepResolveError::DeniedVisibility);
        }
        Err(StepLookupError::NotFound) => {
            // (fallthrough)
        }
    }

    // Otherwise, attempt to follow a global import.
    'glob_import: {
        // Ensure that we're not reentrantly trying to glob-import from the same module.
        if !reentrant_glob_lookups.insert(finger) {
            break 'glob_import;
        }

        // Collect resolutions
        let mut first_resolution = None::<(R::Item, Span<'db>)>;

        for use_idx in 0..resolver.global_use_count(finger) {
            let target = match resolver.global_use_target(vis_ctxt, finger, use_idx) {
                Ok(target) => target,
                Err(StepLookupError::NotFound) | Err(StepLookupError::NotVisible) => {
                    continue;
                }
            };

            let resolution = resolve_step_inner(
                resolver,
                local_crate_root,
                vis_ctxt,
                target,
                AstPathPart::new_ident(part),
                reentrant_glob_lookups,
            );

            let resolution = match resolution {
                Ok(v) => v,
                Err(
                    StepResolveError::CannotSuperInRoot
                    | StepResolveError::CannotKeywordOnNonModule(_),
                ) => {
                    unreachable!()
                }
                Err(StepResolveError::Ambiguous(other_resolutions)) => {
                    return Err(StepResolveError::Ambiguous(other_resolutions));
                }
                Err(StepResolveError::DeniedVisibility | StepResolveError::NotFound) => {
                    continue;
                }
            };

            let resolution_span = resolver.global_use_span(finger, use_idx);

            if let Some((first_resolution, first_resolution_span)) = first_resolution {
                if resolution != first_resolution {
                    return Err(StepResolveError::Ambiguous([
                        (first_resolution, first_resolution_span),
                        (resolution, resolution_span),
                    ]));
                }
            } else {
                first_resolution = Some((resolution, resolution_span));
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
    Err(StepResolveError::NotFound)
}
