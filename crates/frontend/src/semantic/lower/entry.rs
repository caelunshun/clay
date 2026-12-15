use crate::{
    base::{Diag, HasSpan as _, LeafDiag, Span, Symbol},
    parse::{
        ast::{
            AstAttribute, AstBarePath, AstBlock, AstExpr, AstExprField, AstExprKind, AstFnDef,
            AstImplLikeMemberKind, AstItem, AstItemEnum, AstItemFn, AstItemImpl,
            AstItemModuleContents, AstItemStruct, AstItemTrait, AstItemTypeAlias, AstMatchArm,
            AstPathPart, AstPathPartKind, AstPathPartKw, AstRangeExpr, AstReturnTy, AstStmtKind,
            AstStructKind, AstStructRest, AstTraitClauseList, AstTreePath, AstTreePathKind, AstTy,
            AstVisibility, AstVisibilityKind,
        },
        token::Ident,
    },
    semantic::{
        lower::{
            bootstrap::lower_synthetic_module,
            func::pat::{PatLocalBranchResolver, PatLowerContext},
            modules::{
                BuilderItemId, BuilderModuleTree, FrozenModuleResolver, FrozenVisibilityResolver,
                ItemCategory, PathResolver, VisibilityResolver,
            },
            resolver::NameResolver,
        },
        syntax::{
            AdtCtor, AdtCtorField, AdtCtorFieldIdx, AdtCtorOwner, AdtCtorSyntax, AdtEnumVariant,
            AdtEnumVariantIdx, AdtItem, AdtKind, AdtKindEnum, AdtKindStruct, AnyGeneric, Crate,
            DebruijnAbsolute, DebruijnTop, EnumVariantItem, FnArg, FnDef, FnDefOwner, FnItem,
            GenericBinder, HirLabelledBlock, HirLocal, ImplItem, Item, ItemKind, LocalNameSymbol,
            ModuleItem, RegionGeneric, SigTy, SigTyKind, TraitItem, TypeAliasItem, TypeGeneric,
            Visibility,
        },
    },
    utils::{
        format::{SimpleListFormatGlue, format_list},
        salsa::ListIntern,
    },
};
use balsa::{LateInit, Obj, ObjBuilder, ObjIterExt, ObjPointee as _, Session};
use clay_core::FastHashMap;
use hashbrown::hash_map;
use index_vec::{IndexSlice, IndexVec};
use salsa::SalsaValue;
use std::{cell::Cell, rc::Rc};

// === Driver === //

pub fn lower_full_ast<'db, 'ast>(
    s: &'db Session,
    krate_name: Symbol<'db>,
    ast: &'ast AstItemModuleContents<'db>,
    extend_prelude: impl FnOnce(&mut UseLowerCtxt<'db, 'ast>),
) -> Obj<'db, Crate<'db>> {
    // TODO: make this much more fine-grained
    let hir_builder = ObjBuilder::new(s, "HIR", 0);

    // Build the module tree.
    let mut ctxt = UseLowerCtxt {
        tree: BuilderModuleTree::new(s),
        inter_tasks: Vec::new(),
    };

    ctxt.lower_module(BuilderItemId::ROOT, ast);
    extend_prelude(&mut ctxt);

    let krate = Crate {
        name: krate_name,
        root: LateInit::uninit(),
        prelude: LateInit::uninit(),
        items: LateInit::uninit(),
    }
    .alloc_obj(&hir_builder);

    let index_to_item = ctxt.tree.freeze_and_check(&hir_builder, krate);
    let root = index_to_item[BuilderItemId::ROOT];
    let prelude = index_to_item[BuilderItemId::PRELUDE];

    let UseLowerCtxt {
        tree: _,
        inter_tasks,
    } = ctxt;

    // Lower inter-item properties.
    let mut intra_tasks = Vec::new();

    InterItemLowerCtxt {
        session: s,
        hir_builder: &hir_builder,
        root,
        scope: root,
        target: root,
        intra_tasks: &mut intra_tasks,
        index_to_item: &index_to_item,
    }
    .lower_module(ast, None);

    lower_synthetic_module(&hir_builder, prelude);

    for InterTask {
        target,
        scope,
        mut handler,
    } in inter_tasks
    {
        handler(&mut InterItemLowerCtxt {
            session: s,
            hir_builder: &hir_builder,
            root,
            scope: index_to_item[scope],
            target: index_to_item[target],
            intra_tasks: &mut intra_tasks,
            index_to_item: &index_to_item,
        });
    }

    // Lower intra-item properties.
    for IntraLowerTask {
        scope,
        target,
        mut handler,
    } in intra_tasks
    {
        handler(IntraItemLowerCtxt {
            session: s,
            hir_builder: &hir_builder,
            root,
            scope,
            target,
            generic_debruijn: DebruijnTop::ZERO,
            generic_ty_names: NameResolver::new(),
            generic_re_names: NameResolver::new(),
            func_local_names: NameResolver::new(),
            block_label_names: NameResolver::new(),
            innermost_block: None,
        });
    }

    LateInit::init(s, &krate.r(s).items, index_to_item.raw);

    krate
}

// === First Phase === //

pub struct UseLowerCtxt<'db, 'ast> {
    tree: BuilderModuleTree<'db>,
    inter_tasks: Vec<InterTask<'db, 'ast>>,
}

struct InterTask<'db, 'ast> {
    scope: BuilderItemId,
    target: BuilderItemId,
    handler: Box<dyn 'ast + FnMut(&mut InterItemLowerCtxt<'db, '_, '_, 'ast>)>,
}

impl<'db, 'ast> UseLowerCtxt<'db, 'ast> {
    pub fn session(&self) -> &'db Session {
        self.tree.session()
    }

    pub fn queue_task(
        &mut self,
        scope: BuilderItemId,
        target: BuilderItemId,
        task: impl 'ast + FnOnce(&mut InterItemLowerCtxt<'db, '_, '_, 'ast>),
    ) {
        let mut task = Some(task);

        self.inter_tasks.push(InterTask {
            scope,
            target,
            handler: Box::new(move |cx| task.take().unwrap()(cx)),
        });
    }

    pub fn lower_module(
        &mut self,
        parent_id: BuilderItemId,
        ast: &'ast AstItemModuleContents<'db>,
    ) {
        for item in &ast.items {
            self.lower_item(parent_id, item);
        }
    }

    pub fn lower_item(&mut self, parent_id: BuilderItemId, ast: &'ast AstItem<'db>) {
        let s = self.session();

        match ast {
            AstItem::Mod(item) => {
                let item_id = self.tree.push_named_item(
                    parent_id,
                    item.base.vis.clone(),
                    ItemCategory::Module,
                    item.name,
                );

                self.queue_task(item_id, item_id, |cx| {
                    cx.lower_module(
                        item.contents.as_ref().unwrap(),
                        Some(&item.base.outer_attrs),
                    )
                });

                self.lower_module(item_id, item.contents.as_ref().unwrap());
            }
            AstItem::Use(item) => {
                let mut prefix = Vec::new();

                self.lower_use(parent_id, &item.base.vis, &mut prefix, &item.path);
            }
            AstItem::Trait(item) => {
                let item_id = self.tree.push_named_item(
                    parent_id,
                    item.base.vis.clone(),
                    ItemCategory::Trait,
                    item.name,
                );

                self.queue_task(parent_id, item_id, |cx| {
                    cx.lower_trait(item);
                });
            }
            AstItem::Impl(item) => {
                if !item.base.vis.kind.is_omitted() {
                    Diag::span_err(item.base.vis.span, "`impl` blocks cannot have visibilities")
                        .emit();
                }

                let item_id = self
                    .tree
                    .push_unnamed_item(parent_id, ItemCategory::Impl, None);

                self.queue_task(parent_id, item_id, |cx| {
                    cx.lower_impl(item);
                });
            }
            AstItem::Fn(item) => {
                let item_id = self.tree.push_named_item(
                    parent_id,
                    item.base.vis.clone(),
                    ItemCategory::Fn,
                    item.def.name,
                );

                if let Some(body) = &item.def.body {
                    self.lower_expr_items(item_id, body);
                }

                self.queue_task(item_id, item_id, |cx| {
                    cx.lower_fn_item(item);
                });
            }
            AstItem::Struct(item) => {
                let item_id = self.tree.push_named_item(
                    parent_id,
                    item.base.vis.clone(),
                    ItemCategory::Struct,
                    item.name,
                );

                self.queue_task(parent_id, item_id, |cx| {
                    cx.lower_struct(item);
                });
            }
            AstItem::Enum(item) => {
                let item_id = self.tree.push_named_item(
                    parent_id,
                    item.base.vis.clone(),
                    ItemCategory::Enum,
                    item.name,
                );

                self.queue_task(parent_id, item_id, |cx| {
                    cx.lower_enum(item);
                });

                for (idx, variant) in item.variants.iter().enumerate() {
                    let variant_id = self.tree.push_named_item(
                        item_id,
                        AstVisibility {
                            span: Span::dummy(s),
                            kind: AstVisibilityKind::Pub,
                        },
                        ItemCategory::EnumVariant,
                        variant.name,
                    );

                    self.queue_task(parent_id, variant_id, move |cx| {
                        cx.lower_variant(cx.index_to_item[item_id], idx as u32);
                    });
                }
            }
            AstItem::TypeAlias(item) => {
                let item_id = self.tree.push_named_item(
                    parent_id,
                    item.base.vis.clone(),
                    ItemCategory::TypeAlias,
                    item.name,
                );

                self.queue_task(parent_id, item_id, |cx| {
                    cx.lower_type_alias(item);
                });
            }
            AstItem::Error(_, _) => {
                // (ignored)
            }
        }
    }

    pub fn lower_expr_items(&mut self, item_id: BuilderItemId, ast: &'ast AstExpr<'db>) {
        match &ast.kind {
            AstExprKind::Array(elems) => {
                for elem in elems {
                    self.lower_expr_items(item_id, elem);
                }
            }
            AstExprKind::Call(callee, args) => {
                self.lower_expr_items(item_id, callee);

                for arg in args {
                    self.lower_expr_items(item_id, arg);
                }
            }
            AstExprKind::GenericMethodCall {
                target,
                method: _,
                generics: _,
                args,
            } => {
                self.lower_expr_items(item_id, target);

                for arg in args {
                    self.lower_expr_items(item_id, arg);
                }
            }
            AstExprKind::Paren(item) => {
                self.lower_expr_items(item_id, item);
            }
            AstExprKind::Tuple(items) => {
                for item in items {
                    self.lower_expr_items(item_id, item);
                }
            }
            AstExprKind::Binary(_op, lhs, rhs) => {
                self.lower_expr_items(item_id, lhs);
                self.lower_expr_items(item_id, rhs);
            }
            AstExprKind::Unary(_op, target) => {
                self.lower_expr_items(item_id, target);
            }
            AstExprKind::Lit(_lit) => {
                // (empty)
            }
            AstExprKind::Cast(target, _ty) => {
                self.lower_expr_items(item_id, target);
            }
            AstExprKind::Use(target) => {
                self.lower_expr_items(item_id, target);
            }
            AstExprKind::Let(_path, scrutinee, _span) => {
                self.lower_expr_items(item_id, scrutinee);
            }
            AstExprKind::If {
                cond,
                truthy,
                falsy,
            } => {
                self.lower_expr_items(item_id, cond);
                self.lower_block_items(item_id, truthy);

                if let Some(falsy) = falsy {
                    self.lower_expr_items(item_id, falsy);
                }
            }
            AstExprKind::While {
                cond,
                block,
                label: _,
            } => {
                self.lower_expr_items(item_id, cond);
                self.lower_block_items(item_id, block);
            }
            AstExprKind::ForLoop {
                pat: _,
                iter,
                body,
                label: _,
            } => {
                self.lower_expr_items(item_id, iter);
                self.lower_block_items(item_id, body);
            }
            AstExprKind::Loop(block, _label) => {
                self.lower_block_items(item_id, block);
            }
            AstExprKind::Match(scrutinee, arms) => {
                self.lower_expr_items(item_id, scrutinee);

                for AstMatchArm {
                    span: _,
                    pat: _,
                    guard,
                    body,
                } in arms
                {
                    if let Some(guard) = guard {
                        self.lower_expr_items(item_id, guard);
                    }

                    self.lower_expr_items(item_id, body);
                }
            }
            AstExprKind::Block(block, _label) => {
                self.lower_block_items(item_id, block);
            }
            AstExprKind::Assign(lhs, rhs) => {
                self.lower_expr_items(item_id, lhs);
                self.lower_expr_items(item_id, rhs);
            }
            AstExprKind::AssignOp(_op, lhs, rhs) => {
                self.lower_expr_items(item_id, lhs);
                self.lower_expr_items(item_id, rhs);
            }
            AstExprKind::Field(target, _name) => {
                self.lower_expr_items(item_id, target);
            }
            AstExprKind::Index(target, index) => {
                self.lower_expr_items(item_id, target);
                self.lower_expr_items(item_id, index);
            }
            AstExprKind::Range(AstRangeExpr {
                low,
                high,
                limits: _,
            }) => {
                if let Some(low) = low {
                    self.lower_expr_items(item_id, low);
                }

                if let Some(high) = high {
                    self.lower_expr_items(item_id, high);
                }
            }
            AstExprKind::Underscore => {
                // (dead end)
            }
            AstExprKind::Path(_path) => {
                // (dead end)
            }
            AstExprKind::AddrOf(_muta, target) => {
                self.lower_expr_items(item_id, target);
            }
            AstExprKind::Break(_label, value) => {
                if let Some(value) = value {
                    self.lower_expr_items(item_id, value);
                }
            }
            AstExprKind::Continue(_label) => {
                // (dead end)
            }
            AstExprKind::Return(value) => {
                if let Some(value) = value {
                    self.lower_expr_items(item_id, value);
                }
            }
            AstExprKind::Struct(_path, fields, rest) => {
                for AstExprField { name: _, expr } in fields {
                    if let Some(expr) = expr {
                        self.lower_expr_items(item_id, expr);
                    }
                }

                match rest {
                    AstStructRest::Base(rest) => {
                        self.lower_expr_items(item_id, rest);
                    }
                    AstStructRest::Rest(_) | AstStructRest::None => {
                        // (empty)
                    }
                }
            }
            AstExprKind::Error(_err) => {
                // (empty)
            }
        }
    }

    pub fn lower_block_items(&mut self, item_id: BuilderItemId, ast: &'ast AstBlock<'db>) {
        for stmt in &ast.stmts {
            match &stmt.kind {
                AstStmtKind::Item(item) => {
                    self.lower_item(item_id, item);
                }
                AstStmtKind::Expr(_) | AstStmtKind::Let(_) => {
                    // (fallthrough)
                }
            }
        }
    }

    pub fn lower_use(
        &mut self,
        mod_id: BuilderItemId,
        visibility: &AstVisibility<'db>,
        prefix: &mut Vec<AstPathPart<'db>>,
        ast: &AstTreePath<'db>,
    ) {
        let s = self.session();
        let old_len = prefix.len();
        prefix.extend_from_slice(&ast.base);

        match &ast.kind {
            AstTreePathKind::Direct(rename) => 'direct: {
                let name = rename
                    .map(AstPathPart::new_ident)
                    .unwrap_or(prefix.last().copied().unwrap());

                let name = match name.kind() {
                    AstPathPartKind::Keyword(_, AstPathPartKw::Crate) => {
                        Diag::span_err(
                            name.span(s),
                            "crate root imports need to be explicitly named",
                        )
                        .emit();

                        break 'direct;
                    }
                    AstPathPartKind::Keyword(_, AstPathPartKw::Super) => {
                        Diag::span_err(name.span(s), "invalid name for import").emit();

                        break 'direct;
                    }
                    AstPathPartKind::Keyword(_, AstPathPartKw::Self_) => {
                        let Some(new_name) = prefix[..prefix.len() - 1]
                            .last()
                            .copied()
                            .and_then(|name| name.ident())
                        else {
                            Diag::span_err(
                                name.span(s),
                                "`self` imports are only allowed after an identifier",
                            )
                            .emit();

                            break 'direct;
                        };

                        Ident {
                            span: name.span(s),
                            text: new_name.text,
                            raw: new_name.raw,
                        }
                    }
                    AstPathPartKind::Regular(ident) => ident,
                };

                self.tree.push_single_use(
                    mod_id,
                    visibility.clone(),
                    name,
                    AstBarePath {
                        span: ast.span,
                        parts: Rc::from(prefix.as_slice()),
                    },
                );
            }
            AstTreePathKind::Wild(span) => {
                self.tree.push_glob_use(
                    mod_id,
                    visibility.clone(),
                    AstBarePath {
                        span: *span,
                        parts: Rc::from(prefix.as_slice()),
                    },
                );
            }
            AstTreePathKind::Tree(children) => {
                for child in children.iter() {
                    self.lower_use(mod_id, visibility, prefix, child);
                }
            }
        }

        prefix.truncate(old_len);
    }

    pub fn push_prelude_use(&mut self, name: Symbol<'db>, target: Obj<'db, Item<'db>>) {
        let s = self.session();

        self.tree.push_single_external_use(
            BuilderItemId::PRELUDE,
            AstVisibility {
                span: Span::dummy(s),
                kind: AstVisibilityKind::Pub,
            },
            Ident::new(Span::dummy(s), name),
            target,
        );
    }

    pub fn push_prelude_glob(&mut self, target: Obj<'db, Item<'db>>) {
        let s = self.session();

        self.tree.push_glob_external_use(
            BuilderItemId::PRELUDE,
            Span::dummy(s),
            AstVisibility {
                span: Span::dummy(s),
                kind: AstVisibilityKind::Pub,
            },
            target,
        );
    }
}

// === Second Phase === //

pub struct InterItemLowerCtxt<'db, 'builder, 'a, 'ast> {
    pub session: &'db Session,
    pub hir_builder: &'builder ObjBuilder<'db>,
    pub root: Obj<'db, Item<'db>>,
    pub scope: Obj<'db, Item<'db>>,
    pub target: Obj<'db, Item<'db>>,
    pub intra_tasks: &'a mut Vec<IntraLowerTask<'db, 'builder, 'ast>>,
    pub index_to_item: &'a IndexSlice<BuilderItemId, [Obj<'db, Item<'db>>]>,
}

pub struct IntraLowerTask<'db, 'builder, 'ast> {
    scope: Obj<'db, Item<'db>>,
    target: Obj<'db, Item<'db>>,
    handler: Box<dyn 'ast + FnMut(IntraItemLowerCtxt<'db, 'builder>)>,
}

#[derive(Clone)]
pub struct FnDefLowerTask<'db, 'ast> {
    pub def: Obj<'db, FnDef<'db>>,
    pub ast: &'ast AstFnDef<'db>,
    pub generic_clause_lists: Vec<Option<&'ast AstTraitClauseList<'db>>>,
}

impl<'db, 'builder, 'ast> InterItemLowerCtxt<'db, 'builder, '_, 'ast> {
    pub fn queue_task(&mut self, task: impl 'ast + FnOnce(IntraItemLowerCtxt<'db, 'builder>)) {
        let mut task = Some(task);

        self.intra_tasks.push(IntraLowerTask {
            scope: self.scope,
            target: self.target,
            handler: Box::new(move |cx| task.take().unwrap()(cx)),
        });
    }

    pub fn resolve_visibility(&self, vis: &AstVisibility<'db>) -> Visibility<'db> {
        let s = self.session;

        match &vis.kind {
            AstVisibilityKind::Implicit | AstVisibilityKind::Priv => Visibility::PubIn(self.scope),
            AstVisibilityKind::Pub => Visibility::Pub,
            AstVisibilityKind::PubIn(path) => {
                match FrozenVisibilityResolver(s)
                    .resolve_visibility_target(self.root, self.scope, path)
                {
                    Ok(target) => Visibility::PubIn(target),
                    Err(_) => Visibility::Pub,
                }
            }
        }
    }

    pub fn queue_lower_item_attributes(
        &mut self,
        attrs: impl 'ast + IntoIterator<Item = &'ast AstAttribute<'db>>,
    ) where
        'db: 'ast,
    {
        let target = self.target;

        self.queue_task(move |mut cx| cx.lower_item_attributes(target, attrs));
    }

    pub fn lower_module(
        &mut self,
        ast: &'ast AstItemModuleContents<'db>,
        outer_attrs: Option<&'ast [AstAttribute<'db>]>,
    ) {
        let s = self.session;
        let builder = self.hir_builder;

        self.queue_lower_item_attributes(
            ast.inner_attrs
                .iter()
                .chain(outer_attrs.into_iter().flatten()),
        );

        LateInit::init(
            s,
            &self.target.r(s).kind,
            ItemKind::Module(ModuleItem { item: self.target }.alloc_obj(builder)),
        );
    }

    pub fn lower_trait(&mut self, ast: &'ast AstItemTrait<'db>) {
        let s = self.session;
        let builder = self.hir_builder;

        self.queue_lower_item_attributes(&ast.base.outer_attrs);

        let trait_target = TraitItem {
            item: self.target,
            generics: LateInit::uninit(),
            inherits: LateInit::uninit(),
            regular_generic_count: LateInit::uninit(),
            associated_types: LateInit::uninit(),
            methods: LateInit::uninit(),
            name_to_method: LateInit::uninit(),
        }
        .alloc_obj(builder);

        LateInit::init(s, &self.target.r(s).kind, ItemKind::Trait(trait_target));

        // Lower regular generics
        let mut binder = GenericBinder::default();
        let mut generic_clause_lists = Vec::new();

        if let Some(generics) = &ast.generics {
            self.lower_generic_defs(&mut binder, generics, &mut generic_clause_lists);
        }

        let regular_generic_count = binder.defs.len() as u32;

        // Lower members
        let mut associated_types = FastHashMap::default();
        let mut methods = Vec::<FnDefLowerTask>::new();
        let mut name_to_method = FastHashMap::<Symbol, u32>::default();

        for member in &ast.body.members {
            match &member.kind {
                AstImplLikeMemberKind::TypeInherits(name, clauses) => {
                    let generic = TypeGeneric {
                        span: member.span,
                        ident: *name,
                        binder: LateInit::uninit(),
                        clauses: LateInit::uninit(),
                    }
                    .alloc_obj(builder);

                    binder.defs.push(AnyGeneric::Ty(generic));
                    generic_clause_lists.push(Some(clauses));
                    associated_types.insert(name.text, generic);
                }
                AstImplLikeMemberKind::TypeEquals(..) => {
                    Diag::span_err(member.span, "default associated types are not supported")
                        .emit();
                }
                AstImplLikeMemberKind::Fn(ast) => {
                    let method_task = self.lower_fn_def(None, ast);
                    let method = method_task.def;

                    LateInit::init(
                        s,
                        &method.r(s).owner,
                        FnDefOwner::TraitMethod(trait_target, methods.len() as u32),
                    );

                    match name_to_method.entry(method.r(s).name.text) {
                        hash_map::Entry::Occupied(entry) => {
                            let prev = &methods[*entry.get() as usize];

                            Diag::span_err(
                                method.r(s).name.span(s),
                                format_args!(
                                    "method name `{}` used more than once",
                                    method.r(s).name.text,
                                ),
                            )
                            .child(LeafDiag::span_note(
                                prev.def.r(s).name.span(s),
                                "previously defined here",
                            ))
                            .emit();
                        }
                        hash_map::Entry::Vacant(entry) => {
                            entry.insert(methods.len() as u32);
                        }
                    }

                    methods.push(method_task);
                }
                AstImplLikeMemberKind::Error(_) => {
                    // (ignored)
                }
            }
        }

        LateInit::init(
            s,
            &trait_target.r(s).generics,
            self.seal_generic_binder_with_checks(binder),
        );

        LateInit::init(
            s,
            &trait_target.r(s).regular_generic_count,
            regular_generic_count,
        );

        LateInit::init(s, &trait_target.r(s).associated_types, associated_types);
        LateInit::init(
            s,
            &trait_target.r(s).methods,
            methods.iter().map(|v| v.def).collect::<Vec<_>>(),
        );
        LateInit::init(s, &trait_target.r(s).name_to_method, name_to_method);

        self.queue_task(move |cx| {
            cx.lower_trait(
                trait_target,
                ast.inherits.as_ref(),
                methods,
                generic_clause_lists,
            );
        });
    }

    pub fn lower_struct(&mut self, ast: &'ast AstItemStruct<'db>) {
        let s = self.session;
        let builder = self.hir_builder;

        self.queue_lower_item_attributes(&ast.base.outer_attrs);

        let mut generics = GenericBinder::default();
        let mut generic_clause_lists = Vec::new();
        let mut field_tys_to_extend = Vec::new();

        if let Some(ast) = &ast.generics {
            self.lower_generic_defs(&mut generics, ast, &mut generic_clause_lists);
        }

        let target_adt = AdtItem {
            item: self.target,
            generics: self.seal_generic_binder_with_checks(generics),
            kind: LateInit::uninit(),
        }
        .alloc_obj(builder);

        LateInit::init(s, &self.target.r(s).kind, ItemKind::Adt(target_adt));

        let target_struct = AdtKindStruct {
            adt: target_adt,
            ctor: LateInit::uninit(),
        }
        .alloc_obj(builder);

        LateInit::init(s, &target_adt.r(s).kind, AdtKind::Struct(target_struct));

        let ctor = self.lower_struct_ctor(
            AdtCtorOwner::Struct(target_struct),
            &ast.kind,
            &mut field_tys_to_extend,
            /* allow_visibilities */ true,
        );

        LateInit::init(s, &target_struct.r(s).ctor, ctor);

        self.queue_task(move |cx| {
            cx.lower_adt(target_adt, generic_clause_lists, field_tys_to_extend);
        });
    }

    pub fn lower_enum(&mut self, ast: &'ast AstItemEnum<'db>) {
        let s = self.session;
        let builder = self.hir_builder;

        self.queue_lower_item_attributes(&ast.base.outer_attrs);

        let mut generics = GenericBinder::default();
        let mut generic_clause_lists = Vec::new();
        let mut field_tys_to_extend = Vec::new();

        if let Some(ast) = &ast.generics {
            self.lower_generic_defs(&mut generics, ast, &mut generic_clause_lists);
        }

        let target_adt = AdtItem {
            item: self.target,
            generics: self.seal_generic_binder_with_checks(generics),
            kind: LateInit::uninit(),
        }
        .alloc_obj(builder);

        LateInit::init(s, &self.target.r(s).kind, ItemKind::Adt(target_adt));

        let target_enum = AdtKindEnum {
            adt: target_adt,
            variants: LateInit::uninit(),
            by_name: LateInit::uninit(),
        }
        .alloc_obj(builder);

        LateInit::init(s, &target_adt.r(s).kind, AdtKind::Enum(target_enum));

        let mut by_name = FastHashMap::default();
        let variants = ast
            .variants
            .iter()
            .enumerate()
            .map(|(idx, variant_ast)| {
                let idx = AdtEnumVariantIdx::from_usize(idx);

                // Enums already have their variant names checked by the module resolution engine.
                //
                // Rust does this too:
                //
                // ```rust
                // pub enum Whee {
                //     Foo,
                //     Foo,
                // }
                //
                // pub struct Woo {
                //     foo: (),
                //     foo: (),
                // }
                // ```
                //
                // ```
                // error[E0428]: the name `Foo` is defined multiple times
                //  --> src/lib.rs:3:5
                //   |
                // 2 |     Foo,
                //   |     --- previous definition of the type `Foo` here
                // 3 |     Foo,
                //   |     ^^^ `Foo` redefined here
                //   |
                //   = note: `Foo` must be defined only once in the type namespace of this enum
                //
                // error[E0124]: field `foo` is already declared
                //  --> src/lib.rs:8:5
                //   |
                // 7 |     foo: (),
                //   |     ------- `foo` first declared here
                // 8 |     foo: (),
                //   |     ^^^^^^^ field already declared
                // ```
                by_name.entry(variant_ast.name.text).or_insert(idx);

                let variant = AdtEnumVariant {
                    owner: target_enum,
                    idx,
                    span: variant_ast.span,
                    ident: variant_ast.name,
                    ctor: LateInit::uninit(),
                }
                .alloc_obj(builder);

                let ctor = self.lower_struct_ctor(
                    AdtCtorOwner::EnumVariant(variant),
                    &variant_ast.kind,
                    &mut field_tys_to_extend,
                    false,
                );

                LateInit::init(s, &variant.r(s).ctor, ctor);

                variant
            })
            .collect::<IndexVec<_, _>>();

        LateInit::init(s, &target_enum.r(s).variants, variants);
        LateInit::init(s, &target_enum.r(s).by_name, by_name);

        self.queue_task(move |cx| {
            cx.lower_adt(target_adt, generic_clause_lists, field_tys_to_extend);
        });
    }

    pub fn lower_variant(&mut self, owner: Obj<'db, Item<'db>>, idx: u32) {
        let s = self.session;
        let builder = self.hir_builder;

        LateInit::init(s, &self.target.r(s).attrs, Vec::new());
        LateInit::init(
            s,
            &self.target.r(s).kind,
            ItemKind::EnumVariant(
                EnumVariantItem {
                    item: self.target,
                    owner,
                    idx,
                }
                .alloc_obj(builder),
            ),
        );
    }

    pub fn lower_struct_ctor(
        &mut self,
        owner: AdtCtorOwner<'db>,
        ast: &'ast AstStructKind<'db>,
        field_tys_to_extend: &mut Vec<(&'ast AstTy<'db>, &'db LateInit<SigTy<'db>>)>,
        allow_visibilities: bool,
    ) -> Obj<'db, AdtCtor<'db>> {
        let s = self.session;
        let builder = self.hir_builder;

        let resolve_vis = move |this: &mut Self, vis: &AstVisibility<'db>| -> Visibility<'db> {
            if !allow_visibilities {
                if !vis.kind.is_omitted() {
                    Diag::span_err(vis.span, "enum fields are all implicitly public").emit();
                }

                return Visibility::Pub;
            }

            this.resolve_visibility(vis)
        };

        match ast {
            AstStructKind::Unit => AdtCtor {
                owner,
                syntax: AdtCtorSyntax::Unit,
                fields: IndexVec::new(),
            }
            .alloc_obj(builder),
            AstStructKind::Tuple(ast) => {
                let fields = ast
                    .iter()
                    .enumerate()
                    .map(|(idx, field)| AdtCtorField {
                        span: field.span,
                        idx: AdtCtorFieldIdx::from_usize(idx),
                        vis: resolve_vis(self, &field.vis),
                        ident: None,
                        ty: LateInit::uninit(),
                    })
                    .collect::<IndexVec<_, _>>();

                let kind = AdtCtor {
                    owner,
                    syntax: AdtCtorSyntax::Tuple,
                    fields,
                }
                .alloc_obj(builder);

                field_tys_to_extend.extend(
                    ast.iter()
                        .enumerate()
                        .map(|(idx, ast)| (&ast.ty, &kind.r(s).fields[idx].ty)),
                );

                kind
            }
            AstStructKind::Struct(ast) => {
                let mut by_name = FastHashMap::<Symbol, AdtCtorFieldIdx>::default();

                let fields = ast
                    .iter()
                    .enumerate()
                    .map(|(idx, field)| {
                        let idx = AdtCtorFieldIdx::from_usize(idx);

                        match by_name.entry(field.name.text) {
                            hash_map::Entry::Occupied(entry) => {
                                Diag::span_err(field.span, "duplicate field name")
                                    .child(LeafDiag::span_note(
                                        ast[entry.get().index()].name.span(s),
                                        "name first used here",
                                    ))
                                    .emit();
                            }
                            hash_map::Entry::Vacant(entry) => {
                                entry.insert(idx);
                            }
                        }

                        AdtCtorField {
                            span: field.span,
                            idx,
                            vis: resolve_vis(self, &field.vis),
                            ident: Some(field.name),
                            ty: LateInit::uninit(),
                        }
                    })
                    .collect::<IndexVec<_, _>>();

                let kind = AdtCtor {
                    owner,
                    syntax: AdtCtorSyntax::Named(by_name),
                    fields,
                }
                .alloc_obj(builder);

                field_tys_to_extend.extend(
                    ast.iter()
                        .enumerate()
                        .map(|(idx, ast)| (&ast.ty, &kind.r(s).fields[idx].ty)),
                );

                kind
            }
        }
    }

    pub fn lower_impl(&mut self, ast: &'ast AstItemImpl<'db>) {
        let s = self.session;
        let builder = self.hir_builder;

        let mut generics = GenericBinder::default();
        let mut generic_clause_lists = Vec::new();

        if let Some(ast) = &ast.generics {
            self.lower_generic_defs(&mut generics, ast, &mut generic_clause_lists);
        }

        let target_impl = ImplItem {
            item: self.target,
            generics: self.seal_generic_binder_with_checks(generics),
            trait_: LateInit::uninit(),
            target: LateInit::uninit(),
            methods: LateInit::uninit(),
        }
        .alloc_obj(builder);

        LateInit::init(s, &self.target.r(s).kind, ItemKind::Impl(target_impl));

        let mut method_defs = Vec::new();

        for member in &ast.body.members {
            let AstImplLikeMemberKind::Fn(def) = &member.kind else {
                continue;
            };

            // Keep `owner` uninit until later.
            let impl_vis = self.resolve_visibility(&member.vis);
            method_defs.push(self.lower_fn_def(Some(impl_vis), def));
        }

        self.queue_lower_item_attributes(&ast.base.outer_attrs);
        self.queue_task(move |cx| {
            cx.lower_impl(target_impl, ast, generic_clause_lists, method_defs)
        });
    }

    pub fn lower_fn_item(&mut self, ast: &'ast AstItemFn<'db>) {
        let s = self.session;
        let builder = self.hir_builder;

        self.queue_lower_item_attributes(&ast.base.outer_attrs);

        let target_def = FnItem {
            item: self.target,
            def: LateInit::uninit(),
        }
        .alloc_obj(builder);

        let fn_task = self.lower_fn_def(None, &ast.def);
        LateInit::init(s, &fn_task.def.r(s).owner, FnDefOwner::Item(target_def));
        LateInit::init(s, &target_def.r(s).def, fn_task.def);

        LateInit::init(s, &self.target.r(s).kind, ItemKind::Fn(target_def));

        self.queue_task(|mut ctxt| ctxt.lower_fn_def(fn_task));
    }

    #[must_use]
    pub fn lower_fn_def(
        &mut self,
        impl_vis: Option<Visibility<'db>>,
        ast: &'ast AstFnDef<'db>,
    ) -> FnDefLowerTask<'db, 'ast> {
        let builder = self.hir_builder;

        let mut generics = GenericBinder::default();
        let mut generic_clause_lists = Vec::new();

        if let Some(ast) = &ast.generics {
            self.lower_generic_defs(&mut generics, ast, &mut generic_clause_lists);
        }

        let def = FnDef {
            span: ast.span,
            owner: LateInit::uninit(),
            name: ast.name,
            impl_vis,
            generics: self.seal_generic_binder_with_checks(generics),
            has_self_param: LateInit::uninit(),
            args: LateInit::uninit(),
            ret_ty: LateInit::uninit(),
            hir_body: LateInit::uninit(),
            thir_body: LateInit::uninit(),
            mir_body: LateInit::uninit(),
        }
        .alloc_obj(builder);

        FnDefLowerTask {
            def,
            ast,
            generic_clause_lists,
        }
    }

    pub fn lower_type_alias(&mut self, ast: &'ast AstItemTypeAlias<'db>) {
        let s = self.session;
        let builder = self.hir_builder;

        let mut generics = GenericBinder::default();
        let mut generic_clause_lists = Vec::new();

        if let Some(ast) = &ast.generics {
            self.lower_generic_defs(&mut generics, ast, &mut generic_clause_lists);
        }

        let def = TypeAliasItem {
            item: self.target,
            generics: self.seal_generic_binder_with_checks(generics),
            body: LateInit::uninit(),
        }
        .alloc_obj(builder);

        LateInit::init(s, &self.target.r(s).kind, ItemKind::TypeAlias(def));

        self.queue_lower_item_attributes(&ast.base.outer_attrs);

        self.queue_task(move |cx| {
            cx.lower_type_alias(def, ast, generic_clause_lists);
        });
    }
}

// === Third Phase === //

pub struct IntraItemLowerCtxt<'db, 'builder> {
    pub session: &'db Session,
    pub hir_builder: &'builder ObjBuilder<'db>,
    pub root: Obj<'db, Item<'db>>,
    pub scope: Obj<'db, Item<'db>>,
    pub target: Obj<'db, Item<'db>>,
    pub generic_debruijn: DebruijnTop,
    pub generic_ty_names: NameResolver<Symbol<'db>, DefinedGenericTy<'db>>,
    pub generic_re_names: NameResolver<Symbol<'db>, DefinedGenericRe<'db>>,
    pub func_local_names: NameResolver<LocalNameSymbol<'db>, Obj<'db, HirLocal<'db>>>,
    pub block_label_names: NameResolver<Symbol<'db>, HirLabelledBlock<'db>>,
    pub innermost_block: Option<HirLabelledBlock<'db>>,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum DefinedGenericTy<'db> {
    Sig(Obj<'db, TypeGeneric<'db>>),
    Hrtb(Span<'db>, DebruijnAbsolute),
}

impl<'db> DefinedGenericTy<'db> {
    pub fn span(self, s: &'db Session) -> Span<'db> {
        match self {
            DefinedGenericTy::Sig(def) => def.r(s).span,
            DefinedGenericTy::Hrtb(span, _) => span,
        }
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum DefinedGenericRe<'db> {
    Sig(Obj<'db, RegionGeneric<'db>>),
    Hrtb(Span<'db>, DebruijnAbsolute),
}

impl<'db> DefinedGenericRe<'db> {
    pub fn span(self, s: &'db Session) -> Span<'db> {
        match self {
            DefinedGenericRe::Sig(def) => def.r(s).span,
            DefinedGenericRe::Hrtb(span, _) => span,
        }
    }
}

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn scoped<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let old_top = self.generic_debruijn.clone();
        self.generic_ty_names.push_rib();
        self.generic_re_names.push_rib();
        self.block_label_names.push_rib();
        self.func_local_names.push_rib();

        let ret = f(self);

        self.generic_ty_names.pop_rib();
        self.generic_re_names.pop_rib();
        self.block_label_names.pop_rib();
        self.func_local_names.pop_rib();
        self.generic_debruijn = old_top;

        ret
    }

    pub fn lower_trait<'ast>(
        mut self,
        item: Obj<'db, TraitItem<'db>>,
        inherits: Option<&AstTraitClauseList<'db>>,
        methods: Vec<FnDefLowerTask<'db, 'ast>>,
        generic_clause_lists: Vec<Option<&'ast AstTraitClauseList<'db>>>,
    ) {
        let s = self.session;

        self.define_generics_in_binder(*item.r(s).generics);
        self.lower_generic_def_clauses(*item.r(s).generics, &generic_clause_lists);

        LateInit::init(s, &item.r(s).inherits, self.lower_clauses(inherits));

        for method in methods {
            self.lower_fn_def(method);
        }
    }

    pub fn lower_impl<'ast>(
        mut self,
        item: Obj<'db, ImplItem<'db>>,
        ast: &AstItemImpl<'db>,
        generic_clause_lists: Vec<Option<&'ast AstTraitClauseList<'db>>>,
        method_defs: Vec<FnDefLowerTask<'db, 'ast>>,
    ) {
        let s = self.session;

        self.define_generics_in_binder(item.r(s).generics);
        self.lower_generic_def_clauses(item.r(s).generics, &generic_clause_lists);

        // Lower function definitions
        let method_defs = method_defs
            .into_iter()
            .map(|task| {
                let def = task.def;
                self.lower_fn_def(task);
                def
            })
            .collect::<Vec<_>>();

        // Lower source trait
        let (for_ty, for_trait) = match (&ast.first_ty, &ast.second_ty) {
            (for_trait, Some(for_ty)) => {
                let for_ty = self.lower_ty(for_ty);

                // Validate members
                for member in &ast.body.members {
                    if !member.vis.kind.is_omitted() {
                        Diag::span_err(
                            member.vis.span,
                            "trait `impl` block members cannot have visibilities",
                        )
                        .emit();
                    }

                    match &member.kind {
                        AstImplLikeMemberKind::TypeEquals(_, _) => {
                            // (verified in `lower_trait_instance_of_impl_block`)
                        }
                        AstImplLikeMemberKind::TypeInherits(name, _) => {
                            Diag::span_err(
                                name.span(s),
                                "all associated type parameters must be specified in an `impl` \
                                 block",
                            )
                            .emit();
                        }
                        AstImplLikeMemberKind::Fn(def) => {
                            if def.body.is_none() {
                                Diag::span_err(def.name.span(s), "missing method body").emit();
                            }
                        }
                        AstImplLikeMemberKind::Error(_) => {
                            // (trivially accepted)
                        }
                    }
                }

                // Lower signature
                if let Ok(for_trait) = self.lower_trait_instance_of_impl_block(for_trait, &ast.body)
                {
                    (for_ty, Some(for_trait))
                } else {
                    (for_ty, None)
                }
            }
            (for_ty, None) => {
                let for_ty = self.lower_ty(for_ty);

                // Validate members
                for member in &ast.body.members {
                    match &member.kind {
                        AstImplLikeMemberKind::TypeEquals(ident, _)
                        | AstImplLikeMemberKind::TypeInherits(ident, _) => {
                            Diag::span_err(
                                ident.span(s),
                                "associated types cannot be specified in inherent `impl` blocks",
                            )
                            .emit();
                        }
                        AstImplLikeMemberKind::Fn(def) => {
                            if def.body.is_none() {
                                Diag::span_err(def.name.span(s), "missing method body").emit();
                            }
                        }
                        AstImplLikeMemberKind::Error(_) => {
                            // (accepted)
                        }
                    }
                }

                (for_ty, None)
            }
        };

        LateInit::init(s, &item.r(s).target, for_ty);
        LateInit::init(s, &item.r(s).trait_, for_trait);

        // Establish a method order.
        let method_defs = if let Some(for_trait) = for_trait {
            let for_trait = for_trait.def;
            let mut new_method_defs = (0..for_trait.r(s).methods.len())
                .map(|_| None::<Obj<'db, FnDef<'db>>>)
                .collect::<Vec<_>>();

            for method in method_defs {
                let Some(&idx) = for_trait.r(s).name_to_method.get(&method.r(s).name.text) else {
                    Diag::span_err(
                        method.r(s).name.span(s),
                        format_args!(
                            "trait `{}` does not have method `{}`",
                            FrozenModuleResolver(s).path(for_trait.r(s).item),
                            method.r(s).name.text
                        ),
                    )
                    .emit();

                    continue;
                };

                let idx = idx as usize;

                if let Some(prev) = new_method_defs[idx] {
                    Diag::span_err(
                        method.r(s).name.span(s),
                        format_args!(
                            "implementation of method `{}` provided more than once",
                            prev.r(s).name.text,
                        ),
                    )
                    .child(LeafDiag::span_note(
                        prev.r(s).name.span(s),
                        "previously implemented here",
                    ))
                    .emit();

                    continue;
                }

                new_method_defs[idx] = Some(method);
            }

            let mut missing_names = Vec::new();

            for (base, def) in for_trait.r(s).methods.iter().zip(&new_method_defs) {
                if def.is_some() {
                    continue;
                }

                if base.r(s).hir_body.is_some() {
                    continue;
                }

                missing_names.push(base.r(s).name.text);
            }

            if !missing_names.is_empty() {
                Diag::span_err(
                    ast.first_ty.span,
                    format_args!(
                        "missing definition{} for required method{} {}",
                        if missing_names.len() == 1 { "" } else { "s" },
                        if missing_names.len() == 1 { "" } else { "s" },
                        format_list(
                            missing_names.iter().map(|v| format!("`{v}`")),
                            SimpleListFormatGlue::AND_LIST,
                        ),
                    ),
                )
                .emit();
            }

            new_method_defs
        } else {
            // Just use the user-defined order.
            method_defs.into_iter().map(Some).collect::<Vec<_>>()
        };

        for (i, method) in method_defs.iter().enumerate() {
            let Some(method) = method else {
                continue;
            };

            LateInit::init(
                s,
                &method.r(s).owner,
                FnDefOwner::ImplMethod(item, i as u32),
            );
        }

        LateInit::init(s, &item.r(s).methods, method_defs);
    }

    pub fn lower_adt(
        mut self,
        item: Obj<'db, AdtItem<'db>>,
        generic_clause_lists: Vec<Option<&AstTraitClauseList<'db>>>,
        field_tys_to_extend: Vec<(&AstTy<'db>, &'db LateInit<SigTy<'db>>)>,
    ) {
        let s = self.session;

        self.define_generics_in_binder(item.r(s).generics);
        self.lower_generic_def_clauses(item.r(s).generics, &generic_clause_lists);

        for (ast, to_init) in field_tys_to_extend {
            LateInit::init(s, to_init, self.lower_ty(ast));
        }
    }

    fn lower_fn_def<'ast>(&mut self, task: FnDefLowerTask<'db, 'ast>) {
        self.scoped(|ctxt| ctxt.lower_fn_def_pre_scoped(task))
    }

    fn lower_fn_def_pre_scoped<'ast>(&mut self, task: FnDefLowerTask<'db, 'ast>) {
        let s = self.session;
        let builder = self.hir_builder;

        let FnDefLowerTask {
            def,
            ast,
            generic_clause_lists,
        } = task;

        self.define_generics_in_binder(def.r(s).generics);
        self.lower_generic_def_clauses(def.r(s).generics, &generic_clause_lists);

        let has_self_param = Cell::new(false);

        PatLocalBranchResolver::start(builder, |locals| {
            LateInit::init(
                s,
                &def.r(s).args,
                ast.args
                    .iter()
                    .enumerate()
                    .map(|(idx, arg)| FnArg {
                        span: arg.span,
                        pat: self.lower_pat_inner(
                            &arg.pat,
                            locals,
                            if idx == 0 {
                                PatLowerContext::FnSigFirstToplevel(&has_self_param)
                            } else {
                                PatLowerContext::FnSigSubsequent
                            },
                        ),
                        ty: self.lower_ty(&arg.ty),
                    })
                    .alloc_objs(builder),
            );
        });

        LateInit::init(s, &def.r(s).has_self_param, has_self_param.get());

        LateInit::init(
            s,
            &def.r(s).ret_ty,
            match &ast.ret_ty {
                AstReturnTy::Omitted => {
                    SigTyKind::Tuple(ListIntern::new_empty(s)).wrap(s, Span::dummy(s))
                }
                AstReturnTy::Present(ty) => self.lower_ty(ty),
            },
        );

        LateInit::init(
            s,
            &def.r(s).hir_body,
            ast.body.as_ref().map(|body| self.lower_expr(body)),
        );
    }

    pub fn lower_type_alias(
        mut self,
        item: Obj<'db, TypeAliasItem<'db>>,
        ast: &AstItemTypeAlias<'db>,
        generic_clause_lists: Vec<Option<&AstTraitClauseList<'db>>>,
    ) {
        let s = self.session;

        self.define_generics_in_binder(item.r(s).generics);
        self.lower_generic_def_clauses(item.r(s).generics, &generic_clause_lists);

        LateInit::init(s, &item.r(s).body, self.lower_ty(&ast.body));
    }
}
