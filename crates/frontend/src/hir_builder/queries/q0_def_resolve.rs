use crate::{
    base::{Diag, HasSpan as _, Symbol},
    hir_builder::resolver::{BuilderDefId, BuilderVisibility, ModuleTreeBuilder},
    symbol,
    syntax::{
        ast::{
            AstBarePath, AstBlock, AstExpr, AstExprField, AstExprKind, AstFnDef, AstImplLikeBody,
            AstImplLikeMemberKind, AstItem, AstItemEnum, AstItemFn, AstItemImpl, AstItemModule,
            AstItemModuleContents, AstItemStruct, AstItemTrait, AstItemTypeAlias, AstItemUse,
            AstMatchArm, AstPathPart, AstPathPartKind, AstPathPartKw, AstRangeExpr, AstStmtKind,
            AstStmtLet, AstStructRest, AstTreePath, AstTreePathKind, AstVisibility, Ident,
        },
        defs2::{CrateId, DefId, DefIdDisamb, EnumId, EnumVariantId, StructId, TypeAliasId},
        types::AdtEnumVariantIdx,
    },
};
use balsa::Session;
use salsa::Database;
use smallbox::SmallBox;
use std::sync::Arc;

// === AST specify queries === //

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
        let module_root = module_root.ast(s.db());

        let mut ctxt = DefBuildCtxt::new(s);
        ctxt.build_mod_children(BuilderDefId::ROOT, module_root);
        ctxt.finish(crate_name)
    })
}

pub struct DefBuildCtxt<'ast, 'sess>
where
    'ast: 'sess,
{
    builder: ModuleTreeBuilder<'sess>,
    specify_queue: Vec<SmallBox<dyn 'ast + FnMut(&'sess Session, &[DefId]), [usize; 3]>>,
}

impl<'ast, 'sess> DefBuildCtxt<'ast, 'sess> {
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
        task: impl 'ast + FnOnce(&Session, DefId),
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

    pub fn build_mod_children(&mut self, owner: BuilderDefId, ast: &'ast AstItemModuleContents) {
        for item in &ast.items {
            self.build_item(owner, item);
        }
    }

    pub fn build_item(&mut self, owner: BuilderDefId, ast: &'ast AstItem) {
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

    pub fn build_mod(&mut self, owner: BuilderDefId, ast: &'ast AstItemModule) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Module {
                name: ast.name.text,
            },
        );

        self.build_mod_children(owner, ast.contents.as_ref().expect("never completed?"));
    }

    pub fn build_use(&mut self, owner: BuilderDefId, ast: &'ast AstItemUse) {
        self.build_use_tree(owner, &ast.base.vis, &mut Vec::new(), &ast.path);
    }

    pub fn build_use_tree(
        &mut self,
        owner: BuilderDefId,
        visibility: &'ast AstVisibility,
        prefix: &mut Vec<AstPathPart>,
        ast: &'ast AstTreePath,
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
                    self.build_use_tree(owner, visibility, prefix, child);
                }
            }
        }

        prefix.truncate(old_len);
    }

    pub fn build_trait(&mut self, owner: BuilderDefId, ast: &'ast AstItemTrait) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Trait {
                name: ast.name.text,
            },
        );

        self.build_impl_body(owner, &ast.body);
    }

    pub fn build_impl(&mut self, owner: BuilderDefId, ast: &'ast AstItemImpl) {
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

        self.build_impl_body(owner, &ast.body);
    }

    pub fn build_impl_body(&mut self, owner: BuilderDefId, ast: &'ast AstImplLikeBody) {
        for member in &ast.members {
            match &member.kind {
                AstImplLikeMemberKind::Fn(ast) => self.build_fn_def(owner, None, ast),
                AstImplLikeMemberKind::Error(_)
                | AstImplLikeMemberKind::TypeEquals(_, _)
                | AstImplLikeMemberKind::TypeInherits(_, _) => {
                    // (empty)
                }
            }
        }
    }

    pub fn build_fn_item(&mut self, owner: BuilderDefId, ast: &'ast AstItemFn) {
        self.build_fn_def(
            owner,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            &ast.def,
        );
    }

    pub fn build_fn_def(
        &mut self,
        owner: BuilderDefId,
        push_with_visibility: Option<BuilderVisibility>,
        def_ast: &'ast AstFnDef,
    ) {
        let def = self.builder.push_child(
            owner,
            def_ast.name.span,
            push_with_visibility,
            DefIdDisamb::Trait {
                name: def_ast.name.text,
            },
        );

        if let Some(body) = &def_ast.body {
            self.build_expr(def, body);
        }
    }

    pub fn build_exprs(
        &mut self,
        owner: BuilderDefId,
        ast: impl IntoIterator<Item = &'ast AstExpr>,
    ) {
        for ast in ast {
            self.build_expr(owner, ast);
        }
    }

    pub fn build_expr(&mut self, owner: BuilderDefId, ast: &'ast AstExpr) {
        match &ast.kind {
            AstExprKind::Array(elems) => {
                self.build_exprs(owner, elems);
            }
            AstExprKind::Call(callee, args) => {
                self.build_expr(owner, callee);
                self.build_exprs(owner, args);
            }
            AstExprKind::GenericMethodCall {
                target,
                method: _,
                generics: _,
                args,
            } => {
                self.build_expr(owner, target);
                self.build_exprs(owner, args);
            }
            AstExprKind::Paren(expr) => {
                self.build_expr(owner, expr);
            }
            AstExprKind::Tuple(elems) => {
                self.build_exprs(owner, elems);
            }
            AstExprKind::Binary(_op, lhs, rhs) => {
                self.build_expr(owner, lhs);
                self.build_expr(owner, rhs);
            }
            AstExprKind::Unary(_op, expr) => {
                self.build_expr(owner, expr);
            }
            AstExprKind::Lit(_lit) => todo!(),
            AstExprKind::Cast(expr, _ty) => {
                self.build_expr(owner, expr);
            }
            AstExprKind::Use(expr) => {
                self.build_expr(owner, expr);
            }
            AstExprKind::Let(_pat, expr, _span) => {
                self.build_expr(owner, expr);
            }
            AstExprKind::If {
                cond,
                truthy,
                falsy,
            } => {
                self.build_expr(owner, cond);
                self.build_block(owner, truthy);
                self.build_exprs(owner, falsy.as_deref());
            }
            AstExprKind::While {
                cond,
                block,
                label: _,
            } => {
                self.build_expr(owner, cond);
                self.build_block(owner, block);
            }
            AstExprKind::ForLoop {
                pat: _,
                iter,
                body,
                label: _,
            } => {
                self.build_expr(owner, iter);
                self.build_block(owner, body);
            }
            AstExprKind::Loop(body, _label) => {
                self.build_block(owner, body);
            }
            AstExprKind::Match(scrutinee, arms) => {
                self.build_expr(owner, scrutinee);

                for AstMatchArm {
                    span: _,
                    pat: _,
                    guard,
                    body,
                } in arms
                {
                    self.build_exprs(owner, guard.as_deref());
                    self.build_expr(owner, body);
                }
            }
            AstExprKind::Block(block, _label) => {
                self.build_block(owner, block);
            }
            AstExprKind::Assign(lhs, rhs) => {
                self.build_expr(owner, lhs);
                self.build_expr(owner, rhs);
            }
            AstExprKind::AssignOp(_op, lhs, rhs) => {
                self.build_expr(owner, lhs);
                self.build_expr(owner, rhs);
            }
            AstExprKind::Field(expr, _name) => {
                self.build_expr(owner, expr);
            }
            AstExprKind::Index(expr, index) => {
                self.build_expr(owner, expr);
                self.build_expr(owner, index);
            }
            AstExprKind::Range(AstRangeExpr {
                low,
                high,
                limits: _,
            }) => {
                self.build_exprs(owner, low.as_deref());
                self.build_exprs(owner, high.as_deref());
            }
            AstExprKind::AddrOf(_muta, expr) => {
                self.build_expr(owner, expr);
            }
            AstExprKind::Break(_label, expr) => {
                self.build_exprs(owner, expr.as_deref());
            }
            AstExprKind::Return(expr) => {
                self.build_exprs(owner, expr.as_deref());
            }
            AstExprKind::Struct(_path, fields, rest) => {
                self.build_exprs(
                    owner,
                    fields
                        .iter()
                        .flat_map(|AstExprField { name: _, expr }| expr.as_deref()),
                );

                match rest {
                    AstStructRest::Base(expr) => {
                        self.build_expr(owner, expr);
                    }
                    AstStructRest::Rest(_) | AstStructRest::None => {
                        // (empty)
                    }
                }
            }
            AstExprKind::Error(_)
            | AstExprKind::Underscore
            | AstExprKind::Path(_)
            | AstExprKind::Continue(_) => {
                // (empty)
            }
        }
    }

    pub fn build_block(&mut self, owner: BuilderDefId, ast: &'ast AstBlock) {
        let owner = self
            .builder
            .push_child(owner, ast.span, None, DefIdDisamb::BlockScope);

        for stmt in &ast.stmts {
            match &stmt.kind {
                AstStmtKind::Expr(expr) => {
                    self.build_expr(owner, expr);
                }
                AstStmtKind::Let(AstStmtLet {
                    pat: _,
                    ascription: _,
                    init,
                    else_clause,
                }) => {
                    self.build_exprs(owner, init.as_deref());

                    if let Some(else_clause) = else_clause {
                        self.build_block(owner, else_clause);
                    }
                }
                AstStmtKind::Item(item) => {
                    self.build_item(owner, item);
                }
            }
        }
    }

    pub fn build_struct_item(&mut self, owner: BuilderDefId, ast: &'ast AstItemStruct) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Struct {
                name: ast.name.text,
            },
        );

        self.queue_specify(owner, |s, id| {
            ast_for_struct::specify(s.db(), id.expect_struct(s), ast.clone());
        });
    }

    pub fn build_enum_item(&mut self, owner: BuilderDefId, ast: &'ast AstItemEnum) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::Enum {
                name: ast.name.text,
            },
        );

        self.queue_specify(owner, |s, id| {
            ast_for_enum::specify(s.db(), id.expect_enum(s), ast.clone());
        });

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
    }

    pub fn build_type_alias_item(&mut self, owner: BuilderDefId, ast: &'ast AstItemTypeAlias) {
        let owner = self.builder.push_child(
            owner,
            ast.name.span,
            Some(BuilderVisibility::from_ast(owner, ast.base.vis.clone())),
            DefIdDisamb::TypeAlias {
                name: ast.name.text,
            },
        );

        self.queue_specify(owner, |s, id| {
            ast_for_type_alias::specify(s.db(), id.expect_type_alias(s), ast.clone());
        });
    }
}
