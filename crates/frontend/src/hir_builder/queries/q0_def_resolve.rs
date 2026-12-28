use crate::{
    base::{Diag, HasSpan as _, Span, anon_delay_bug},
    bool_enum,
    hir_builder::resolver::{BuilderVisibility, ModuleTreeBuilder},
    symbol,
    syntax::{
        ast::{
            AstBarePath, AstBlock, AstFnDef, AstItem, AstItemBase, AstItemContainer, AstItemEnum,
            AstItemExtern, AstItemFn, AstItemImpl, AstItemInline, AstItemModule, AstItemStruct,
            AstItemTrait, AstItemTypeAlias, AstItemUse, AstItemWipExtern, AstPathPart,
            AstPathPartKind, AstPathPartKw, AstTreePath, AstTreePathKind, AstVisibility,
            AstVisitorFunc, AstVisitorItem, AstVisitorSignature, AstVisitorToken, Ident,
        },
        defs2::{
            BuilderDefId, CrateInfo, CrateId, DefId, DefIdDisamb, DefItemId, EnumId,
            EnumVariantId, FnId, ImplId, ModuleId, StructId, TraitId, TypeAliasId,
        },
        types::AdtEnumVariantIdx,
    },
};
use balsa::Session;
use index_vec::IndexSlice;
use salsa::{AsId, Database};
use smallbox::SmallBox;
use std::{convert::Infallible, mem, ops::ControlFlow, sync::Arc};

// === AST specify queries === //

#[salsa::tracked(specify)]
pub fn ast_for_mod(db: &dyn Database, id: ModuleId) -> AstItemModule {
    _ = (db, id);
    unreachable!("never initialized");
}

#[salsa::tracked(specify)]
pub fn ast_for_trait(db: &dyn Database, id: TraitId) -> AstItemTrait {
    _ = (db, id);
    unreachable!("never initialized");
}

#[salsa::tracked(specify)]
pub fn ast_for_impl(db: &dyn Database, id: ImplId) -> AstItemImpl {
    _ = (db, id);
    unreachable!("never initialized");
}

#[salsa::tracked(specify)]
pub fn ast_for_fn(db: &dyn Database, id: FnId) -> AstItemFn {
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

// === AST Building === //

#[salsa::tracked(no_lifetime)]
pub struct AstModuleNoEqWrapper {
    #[tracked]
    #[no_eq]
    pub ast: AstItemContainer,
}

#[salsa::tracked(no_eq)]
pub fn resolve_ast_to_crate(
    db: &dyn Database,
    crate_info: CrateInfo,
    module_root: AstModuleNoEqWrapper,
) -> CrateId {
    Session::acquire(db, |s| {
        let mut module_root = module_root.ast(s.db()).clone();

        let mut ctxt = DefBuildFromAstCtxt::new(s, crate_info);

        ctxt.build_item_container(
            BuilderOwner {
                id: BuilderDefId::ROOT,
                link_children: ShouldLinkChildren::Yes,
            },
            &mut module_root,
        );

        ctxt.finish()
    })
}

pub struct DefBuildFromAstCtxt<'sess> {
    builder: ModuleTreeBuilder<'sess>,
    specify_queue: Vec<
        SmallBox<dyn 'sess + FnMut(&'sess Session, &IndexSlice<BuilderDefId, [DefId]>), [usize; 3]>,
    >,
}

#[derive(Copy, Clone)]
pub struct BuilderOwner {
    pub id: BuilderDefId,
    pub link_children: ShouldLinkChildren,
}

bool_enum! {
    pub enum ShouldLinkChildren {
        true => Yes;
        false => No;
    }
}

impl<'sess> DefBuildFromAstCtxt<'sess> {
    pub fn new(s: &'sess Session, crate_info: CrateInfo) -> Self {
        Self {
            builder: ModuleTreeBuilder::new(s, crate_info),
            specify_queue: Vec::new(),
        }
    }

    pub fn session(&self) -> &'sess Session {
        self.builder.session()
    }

    pub fn create_def(
        &mut self,
        owner: BuilderOwner,
        base: &AstItemBase,
        disamb: DefIdDisamb,
        link_children: ShouldLinkChildren,
    ) -> BuilderOwner {
        let id = self.builder.push_child(
            owner.id,
            base.span,
            owner
                .link_children
                .is_truthy()
                .then(|| BuilderVisibility::from_ast(owner.id, base.vis.clone())),
            disamb,
        );

        BuilderOwner { id, link_children }
    }

    pub fn queue_specify(
        &mut self,
        task: impl 'sess + FnOnce(&'sess Session, &IndexSlice<BuilderDefId, [DefId]>),
    ) {
        let mut task = Some(task);

        let task = move |s: &'sess Session, id_map: &IndexSlice<BuilderDefId, [DefId]>| {
            task.take().unwrap()(s, id_map);
        };

        self.specify_queue.push(smallbox::smallbox!(task));
    }

    pub fn finish(self) -> CrateId {
        let s = self.session();
        let krate = self.builder.finish();
        let all_def_ids = krate.all_def_ids(s.db());

        for mut task in self.specify_queue {
            task(s, all_def_ids);
        }

        krate
    }

    pub fn build_item_container(&mut self, owner: BuilderOwner, ast: &mut AstItemContainer) {
        for item in &mut ast.items {
            self.build_item(owner, item);
        }
    }

    pub fn build_item(&mut self, owner: BuilderOwner, ast: &mut AstItem) {
        let AstItem::Inline(ast_inner) = mem::replace(
            ast,
            AstItem::WipExtern(AstItemWipExtern::Use), // (placeholder)
        ) else {
            unreachable!()
        };

        let wip = match *ast_inner {
            AstItemInline::Mod(ast) => self.build_mod(owner, ast),
            AstItemInline::Use(ast) => self.build_use(owner, ast),
            AstItemInline::Trait(ast) => self.build_trait(owner, ast),
            AstItemInline::Impl(ast) => self.build_impl(owner, ast),
            AstItemInline::Fn(ast) => self.build_fn_item(owner, ast),
            AstItemInline::Struct(ast) => self.build_struct_item(owner, ast),
            AstItemInline::Enum(ast) => self.build_enum_item(owner, ast),
            AstItemInline::TypeAlias(ast) => self.build_type_alias_item(owner, ast),
            AstItemInline::Error(_item, err) => AstItemWipExtern::Error(err),
        };

        *ast = AstItem::WipExtern(wip);
    }

    pub fn build_mod(&mut self, owner: BuilderOwner, mut ast: AstItemModule) -> AstItemWipExtern {
        let owner = self.create_def(
            owner,
            &ast.base,
            DefIdDisamb::Module {
                name: ast.name.text,
            },
            ShouldLinkChildren::Yes,
        );

        self.build_item_container(owner, ast.contents.as_mut().expect("never completed?"));

        self.queue_specify(move |s, id_map| {
            let id = id_map[owner.id];

            ExportAdjustVisitor {
                session: s,
                id_map,
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_mod(&mut ast);

            ast_for_mod::specify(s.db(), id.expect_module(s), ast);
        });

        AstItemWipExtern::Def(owner.id)
    }

    pub fn build_use(&mut self, owner: BuilderOwner, ast: AstItemUse) -> AstItemWipExtern {
        if owner.link_children.is_falsy() {
            return AstItemWipExtern::Error(anon_delay_bug(
                "`use` should not exist in scope which doesn't intend to attach name-resolved \
                 children",
            ));
        }

        self.build_use_tree(owner.id, &ast.base.vis, &ast.path, &mut Vec::new());
        AstItemWipExtern::Use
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

    pub fn build_trait(&mut self, owner: BuilderOwner, mut ast: AstItemTrait) -> AstItemWipExtern {
        let owner = self.create_def(
            owner,
            &ast.base,
            DefIdDisamb::Trait {
                name: ast.name.text,
            },
            ShouldLinkChildren::No,
        );

        self.build_item_container(owner, &mut ast.body);

        self.queue_specify(move |s, id_map| {
            let id = id_map[owner.id];

            ExportAdjustVisitor {
                session: s,
                id_map,
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_trait(&mut ast);

            ast_for_trait::specify(s.db(), id.expect_trait(s), ast);
        });

        AstItemWipExtern::Def(owner.id)
    }

    pub fn build_impl(&mut self, owner: BuilderOwner, mut ast: AstItemImpl) -> AstItemWipExtern {
        let owner = self.create_def(
            owner,
            &ast.base,
            // TODO: better disamb keys
            DefIdDisamb::Impl {
                of_trait: symbol!(""),
                for_adt: symbol!(""),
            },
            ShouldLinkChildren::No,
        );

        self.build_item_container(owner, &mut ast.body);

        self.queue_specify(move |s, id_map| {
            let id = id_map[owner.id];

            ExportAdjustVisitor {
                session: s,
                id_map,
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_impl(&mut ast);

            ast_for_impl::specify(s.db(), id.expect_impl(s), ast);
        });

        AstItemWipExtern::Def(owner.id)
    }

    pub fn build_fn_item(&mut self, owner: BuilderOwner, mut ast: AstItemFn) -> AstItemWipExtern {
        let owner = self.create_def(
            owner,
            &ast.base,
            DefIdDisamb::Fn {
                name: ast.def.name.text,
            },
            // The block scope will be the `DefId` hosting nested items.
            ShouldLinkChildren::No,
        );

        if let Some(body) = &mut ast.def.body {
            struct SubItemCollector<'a, 'sess> {
                ctxt: &'a mut DefBuildFromAstCtxt<'sess>,
                owner: BuilderDefId,
            }

            impl AstVisitorToken<'_> for SubItemCollector<'_, '_> {
                type Break = Infallible;
            }

            impl AstVisitorSignature<'_> for SubItemCollector<'_, '_> {}

            impl AstVisitorFunc<'_> for SubItemCollector<'_, '_> {
                fn visit_block(&mut self, block: &mut AstBlock) -> ControlFlow<Self::Break> {
                    self.owner = self.ctxt.builder.push_child(
                        self.owner,
                        block.span,
                        None,
                        DefIdDisamb::BlockScope,
                    );

                    self.super_block(block)
                }

                fn visit_block_inner_item(
                    &mut self,
                    item: &mut AstItem,
                ) -> ControlFlow<Self::Break> {
                    self.ctxt.build_item(
                        BuilderOwner {
                            id: self.owner,
                            link_children: ShouldLinkChildren::Yes,
                        },
                        item,
                    );
                    ControlFlow::Continue(())
                }
            }

            SubItemCollector {
                ctxt: self,
                owner: owner.id,
            }
            .visit_expr(body);
        }

        self.queue_specify(move |s, id_map| {
            let id = id_map[owner.id];

            ExportAdjustVisitor {
                session: s,
                id_map,
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_item_fn(&mut ast);

            ast_for_fn::specify(s.db(), id.expect_fn(s), ast);
        });

        AstItemWipExtern::Def(owner.id)
    }

    pub fn build_struct_item(
        &mut self,
        owner: BuilderOwner,
        mut ast: AstItemStruct,
    ) -> AstItemWipExtern {
        let owner = self.create_def(
            owner,
            &ast.base,
            DefIdDisamb::Struct {
                name: ast.name.text,
            },
            ShouldLinkChildren::No,
        );

        self.queue_specify(move |s, id_map| {
            let id = id_map[owner.id];

            ExportAdjustVisitor {
                session: s,
                id_map,
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_struct(&mut ast);

            ast_for_struct::specify(s.db(), id.expect_struct(s), ast);
        });

        AstItemWipExtern::Def(owner.id)
    }

    pub fn build_enum_item(
        &mut self,
        owner: BuilderOwner,
        mut ast: AstItemEnum,
    ) -> AstItemWipExtern {
        let owner = self.create_def(
            owner,
            &ast.base,
            DefIdDisamb::Enum {
                name: ast.name.text,
            },
            ShouldLinkChildren::Yes,
        );

        for (idx, variant) in ast.variants.iter().enumerate() {
            let variant_def = self.builder.push_child(
                owner.id,
                variant.name.span,
                Some(BuilderVisibility::Pub),
                DefIdDisamb::EnumVariant {
                    name: variant.name.text,
                },
            );

            self.queue_specify(move |s, id_map| {
                index_of_enum_variant::specify(
                    s.db(),
                    id_map[variant_def].expect_enum_variant(s),
                    AdtEnumVariantIdx::from_usize(idx),
                );
            });
        }

        self.queue_specify(move |s, id_map| {
            let id = id_map[owner.id];

            ExportAdjustVisitor {
                session: s,
                id_map,
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_enum(&mut ast);

            ast_for_enum::specify(s.db(), id.expect_enum(s), ast);
        });

        AstItemWipExtern::Def(owner.id)
    }

    pub fn build_type_alias_item(
        &mut self,
        owner: BuilderOwner,
        mut ast: AstItemTypeAlias,
    ) -> AstItemWipExtern {
        let owner = self.create_def(
            owner,
            &ast.base,
            DefIdDisamb::TypeAlias {
                name: ast.name.text,
            },
            ShouldLinkChildren::No,
        );

        self.queue_specify(move |s, id_map| {
            let id = id_map[owner.id];

            ExportAdjustVisitor {
                session: s,
                id_map,
                stable_owner_id: id.as_id().as_bits(),
            }
            .visit_type_alias(&mut ast);

            ast_for_type_alias::specify(s.db(), id.expect_type_alias(s), ast);
        });

        AstItemWipExtern::Def(owner.id)
    }
}

struct ExportAdjustVisitor<'a> {
    session: &'a Session,
    id_map: &'a IndexSlice<BuilderDefId, [DefId]>,
    stable_owner_id: u64,
}

impl AstVisitorToken<'_> for ExportAdjustVisitor<'_> {
    type Break = Infallible;

    fn visit_span(&mut self, span: &mut Span) -> ControlFlow<Self::Break> {
        *span = span.durable(self.stable_owner_id).erased();
        ControlFlow::Continue(())
    }
}

impl AstVisitorSignature<'_> for ExportAdjustVisitor<'_> {}

impl AstVisitorItem<'_> for ExportAdjustVisitor<'_> {
    fn visit_item_inner_fn_def(&mut self, ast: &mut AstFnDef) -> ControlFlow<Self::Break> {
        self.visit_fn_def_entirely(ast)
    }

    fn visit_item(&mut self, item: &mut AstItem) -> ControlFlow<Self::Break> {
        let AstItem::WipExtern(wip_extern) = *item else {
            unreachable!()
        };

        *item = AstItem::Extern(match wip_extern {
            AstItemWipExtern::Def(builder_id) => AstItemExtern::Def(DefItemId::downcast(
                self.id_map[builder_id].typed(self.session),
            )),
            AstItemWipExtern::Use => AstItemExtern::Use,
            AstItemWipExtern::Error(err) => AstItemExtern::Error(err),
        });

        ControlFlow::Continue(())
    }
}

impl AstVisitorFunc<'_> for ExportAdjustVisitor<'_> {
    fn visit_block_inner_item(&mut self, item: &mut AstItem) -> ControlFlow<Self::Break> {
        self.visit_item(item)?;

        ControlFlow::Continue(())
    }
}
