use crate::{
    base::{Diag, HasSpan as _, Span, Symbol},
    hir_builder::resolver::{BuilderDefId, BuilderVisibility, ModuleTreeBuilder},
    symbol,
    syntax::{
        ast::{
            AstBarePath, AstFnDef, AstImplLikeBody, AstImplLikeMemberKind, AstItem, AstItemEnum,
            AstItemFn, AstItemImpl, AstItemInStmt, AstItemModule, AstItemModuleContents,
            AstItemStruct, AstItemTrait, AstItemTypeAlias, AstItemUse, AstPathPart,
            AstPathPartKind, AstPathPartKw, AstTreePath, AstTreePathKind, AstVisibility,
            AstVisitorFunc, AstVisitorItem, AstVisitorSignature, AstVisitorToken, Ident,
        },
        defs2::{CrateId, DefId, DefIdDisamb, EnumId, EnumVariantId, FnId, StructId, TypeAliasId},
        types::AdtEnumVariantIdx,
    },
};
use balsa::Session;
use salsa::{AsId, Database};
use smallbox::SmallBox;
use std::{convert::Infallible, mem, ops::ControlFlow, sync::Arc};

// === AST specify queries === //

#[salsa::tracked(specify)]
pub fn ast_for_fn(db: &dyn Database, id: FnId) -> AstFnDef {
    _ = (db, id);
    unreachable!("never initialized");
}

#[salsa::tracked(specify)]
pub fn ast_for_struct(db: &dyn Database, id: StructId) -> AstItemStruct {
    _ = (db, id);
    unreachable!("never initialized");
}

#[salsa::tracked(specify)]
pub fn ast_for_enum(db: &dyn Database, id: EnumId) -> AstItemEnum {
    _ = (db, id);
    unreachable!("never initialized");
}

#[salsa::tracked(specify)]
pub fn index_of_enum_variant(db: &dyn Database, id: EnumVariantId) -> AdtEnumVariantIdx {
    _ = (db, id);
    unreachable!("never initialized");
}

#[salsa::tracked(specify)]
pub fn ast_for_type_alias(db: &dyn Database, id: TypeAliasId) -> AstItemTypeAlias {
    _ = (db, id);
    unreachable!("never initialized");
}

// === Resolution === //

#[salsa::tracked(no_lifetime)]
pub struct AstModuleNoEqWrapper {
    #[tracked]
    #[no_eq]
    pub ast: AstItemModuleContents,
}

#[salsa::tracked(no_eq)]
pub fn resolve_ast_to_crate(
    db: &dyn Database,
    crate_name: Symbol,
    module_root: AstModuleNoEqWrapper,
) -> CrateId {
    Session::acquire(db, |s| {
        let module_root = module_root.ast(s.db()).clone();

        let mut ctxt = DefBuildCtxt::new(s);
        ctxt.build_mod_children(BuilderDefId::ROOT, module_root);
        ctxt.finish(crate_name)
    })
}

pub struct DefBuildCtxt<'sess> {
    builder: ModuleTreeBuilder<'sess>,
    specify_queue: Vec<SmallBox<dyn 'sess + FnMut(&'sess Session, &[DefId]), [usize; 3]>>,
}

impl<'sess> DefBuildCtxt<'sess> {
    pub fn new(s: &'sess Session) -> Self {
        Self {
            builder: ModuleTreeBuilder::new(s),
            specify_queue: Vec::new(),
        }
    }

    pub fn session(&self) -> &'sess Session {
        self.builder.session()
    }

    pub fn queue_specify(
        &mut self,
        target: BuilderDefId,
        task: impl 'sess + FnOnce(&Session, DefId),
    ) {
        let mut task = Some(task);

        self.specify_queue.push(smallbox::smallbox!(
            move |s: &'sess Session, def_id_map: &[DefId]| {
                task.take().unwrap()(s, def_id_map[target.index()]);
            }
        ));
    }

    pub fn finish(self, crate_name: Symbol) -> CrateId {
        let s = self.session();
        let krate = self.builder.finish(crate_name);
        let all_def_ids = krate.all_def_ids(s.db());

        for mut task in self.specify_queue {
            task(s, all_def_ids);
        }

        krate
    }

    pub fn build_mod_children(&mut self, owner: BuilderDefId, ast: AstItemModuleContents) {
        for item in ast.items {
            self.build_item(owner, item);
        }
    }

    pub fn build_item(&mut self, owner: BuilderDefId, ast: AstItem) {
        match ast {
            AstItem::Mod(ast) => self.build_mod(owner, ast),
            AstItem::Use(ast) => self.build_use(owner, ast),
            AstItem::Trait(ast) => self.build_trait(owner, ast),
            AstItem::Impl(ast) => self.build_impl(owner, ast),
            AstItem::Fn(ast) => self.build_fn_item(owner, ast),
            AstItem::Struct(ast) => self.build_struct_item(owner, ast),
            AstItem::Enum(ast) => self.build_enum_item(owner, ast),
            AstItem::TypeAlias(ast) => self.build_type_alias_item(owner, ast),
            AstItem::Error(_item, _err) => {
                // (empty)
            }
        }
    }

    pub fn build_mod(&mut self, owner: BuilderDefId, ast: AstItemModule) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Module {
                name: ast.name.text,
            },
        );

        self.build_mod_children(owner, ast.contents.expect("never completed?"));
    }

    pub fn build_use(&mut self, owner: BuilderDefId, ast: AstItemUse) {
        self.build_use_tree(owner, &ast.base.vis, &ast.path, &mut Vec::new());
    }

    pub fn build_use_tree(
        &mut self,
        owner: BuilderDefId,
        visibility: &AstVisibility,
        ast: &AstTreePath,
        prefix: &mut Vec<AstPathPart>,
    ) {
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
                            name.span(),
                            "crate root imports need to be explicitly named",
                        )
                        .emit();

                        break 'direct;
                    }
                    AstPathPartKind::Keyword(_, AstPathPartKw::Super) => {
                        Diag::span_err(name.span(), "invalid name for import").emit();

                        break 'direct;
                    }
                    AstPathPartKind::Keyword(_, AstPathPartKw::Self_) => {
                        let Some(new_name) = prefix[..prefix.len() - 1]
                            .last()
                            .copied()
                            .and_then(|name| name.ident())
                        else {
                            Diag::span_err(
                                name.span(),
                                "`self` imports are only allowed after an identifier",
                            )
                            .emit();

                            break 'direct;
                        };

                        Ident {
                            span: name.span(),
                            text: new_name.text,
                            raw: new_name.raw,
                        }
                    }
                    AstPathPartKind::Regular(ident) => ident,
                };

                self.builder.push_single_use(
                    owner,
                    visibility.clone(),
                    name,
                    AstBarePath {
                        span: ast.span,
                        parts: Arc::from(prefix.as_slice()),
                    },
                );
            }
            AstTreePathKind::Wild(span) => {
                self.builder.push_glob_use(
                    owner,
                    visibility.clone(),
                    AstBarePath {
                        span: *span,
                        parts: Arc::from(prefix.as_slice()),
                    },
                );
            }
            AstTreePathKind::Tree(children) => {
                for child in children.iter() {
                    self.build_use_tree(owner, visibility, child, prefix);
                }
            }
        }

        prefix.truncate(old_len);
    }

    pub fn build_trait(&mut self, owner: BuilderDefId, ast: AstItemTrait) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Trait {
                name: ast.name.text,
            },
        );

        self.build_impl_body(owner, ast.body);

        // TODO: attach to `DefId`
    }

    pub fn build_impl(&mut self, owner: BuilderDefId, ast: AstItemImpl) {
        let owner = self.builder.push_child(
            owner,
            ast.base.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            // TODO: better disamb keys
            DefIdDisamb::Impl {
                of_trait: symbol!(""),
                for_adt: symbol!(""),
            },
        );

        self.build_impl_body(owner, ast.body);

        // TODO: attach to `DefId`
    }

    pub fn build_impl_body(&mut self, owner: BuilderDefId, ast: AstImplLikeBody) {
        for member in ast.members {
            match member.kind {
                AstImplLikeMemberKind::Fn(ast) => self.build_fn_def(owner, None, *ast),
                AstImplLikeMemberKind::Error(_)
                | AstImplLikeMemberKind::TypeEquals(_, _)
                | AstImplLikeMemberKind::TypeInherits(_, _) => {
                    // (empty)
                }
            }
        }
    }

    pub fn build_fn_item(&mut self, owner: BuilderDefId, ast: AstItemFn) {
        self.build_fn_def(
            owner,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            ast.def,
        );
    }

    pub fn build_fn_def(
        &mut self,
        owner: BuilderDefId,
        push_with_visibility: Option<BuilderVisibility>,
        mut def_ast: AstFnDef,
    ) {
        let owner = self.builder.push_child(
            owner,
            def_ast.name.span,
            push_with_visibility,
            DefIdDisamb::Trait {
                name: def_ast.name.text,
            },
        );

        if let Some(body) = &mut def_ast.body {
            struct SubItemCollector<'a, 'sess> {
                ctxt: &'a mut DefBuildCtxt<'sess>,
                owner: BuilderDefId,
            }

            impl AstVisitorToken<'_> for SubItemCollector<'_, '_> {
                type Break = Infallible;
            }

            impl AstVisitorSignature<'_> for SubItemCollector<'_, '_> {}

            impl AstVisitorFunc<'_> for SubItemCollector<'_, '_> {
                fn visit_block_inner_item(
                    &mut self,
                    item: &mut AstItemInStmt,
                ) -> ControlFlow<Self::Break> {
                    let AstItemInStmt::Present(item) = mem::replace(item, AstItemInStmt::Taken)
                    else {
                        unreachable!();
                    };

                    self.ctxt.build_item(self.owner, *item);
                    ControlFlow::Continue(())
                }
            }

            SubItemCollector { ctxt: self, owner }.visit_expr(body);
        }

        self.queue_specify(owner, move |s, id| {
            SpanAdjustVisitor {
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_fn_def_entirely(&mut def_ast);

            ast_for_fn::specify(s.db(), id.expect_fn(s), def_ast);
        });
    }

    pub fn build_struct_item(&mut self, owner: BuilderDefId, mut ast: AstItemStruct) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Struct {
                name: ast.name.text,
            },
        );

        self.queue_specify(owner, move |s, id| {
            SpanAdjustVisitor {
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_struct(&mut ast);

            ast_for_struct::specify(s.db(), id.expect_struct(s), ast);
        });
    }

    pub fn build_enum_item(&mut self, owner: BuilderDefId, mut ast: AstItemEnum) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Enum {
                name: ast.name.text,
            },
        );

        for (idx, variant) in ast.variants.iter().enumerate() {
            let variant_def = self.builder.push_child(
                owner,
                variant.name.span,
                Some(BuilderVisibility::Pub),
                DefIdDisamb::EnumVariant {
                    name: variant.name.text,
                },
            );

            self.queue_specify(variant_def, move |s, id| {
                index_of_enum_variant::specify(
                    s.db(),
                    id.expect_enum_variant(s),
                    AdtEnumVariantIdx::from_usize(idx),
                );
            });
        }

        self.queue_specify(owner, move |s, id| {
            SpanAdjustVisitor {
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_enum(&mut ast);

            ast_for_enum::specify(s.db(), id.expect_enum(s), ast);
        });
    }

    pub fn build_type_alias_item(&mut self, owner: BuilderDefId, mut ast: AstItemTypeAlias) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::TypeAlias {
                name: ast.name.text,
            },
        );

        self.queue_specify(owner, move |s, id| {
            SpanAdjustVisitor {
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_type_alias(&mut ast);

            ast_for_type_alias::specify(s.db(), id.expect_type_alias(s), ast);
        });
    }
}

struct SpanAdjustVisitor {
    stable_owner_id: u64,
}

impl AstVisitorToken<'_> for SpanAdjustVisitor {
    type Break = Infallible;

    fn visit_span(&mut self, span: &mut Span) -> ControlFlow<Self::Break> {
        *span = span.durable(self.stable_owner_id).erased();
        ControlFlow::Continue(())
    }
}

impl AstVisitorSignature<'_> for SpanAdjustVisitor {}

impl AstVisitorItem<'_> for SpanAdjustVisitor {
    fn visit_item_inner_fn_def(&mut self, ast: &mut AstFnDef) -> ControlFlow<Self::Break> {
        self.visit_fn_def_entirely(ast)
    }
}

impl AstVisitorFunc<'_> for SpanAdjustVisitor {
    fn visit_block_inner_item(&mut self, item: &mut AstItemInStmt) -> ControlFlow<Self::Break> {
        assert!(matches!(item, AstItemInStmt::Taken));

        ControlFlow::Continue(())
    }
}
