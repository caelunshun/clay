use crate::{
    base::{ErrorGuaranteed, Span, Symbol},
    syntax::{
        ast::{
            AstAssignOpKind, AstAttribute, AstBarePath, AstBinOpSpanned, AstBindingMode, AstBlock,
            AstBoolLit, AstEnumVariant, AstExpr, AstExprField, AstExprKind, AstExprPath,
            AstExprPathKind, AstFnArg, AstFnDef, AstGenericParam, AstGenericParamKind,
            AstGenericParamList, AstHrtbBinder, AstImplLikeBody, AstImplLikeMember, AstItem,
            AstItemBase, AstItemEnum, AstItemFn, AstItemImpl, AstItemModule, AstItemModuleContents,
            AstItemStruct, AstItemTrait, AstItemTypeAlias, AstItemTypeAliasBody, AstItemUse,
            AstLit, AstMatchArm, AstMaybeInline, AstNamedSpec, AstOptMutability, AstParamedPath,
            AstParamedPathSegment, AstPat, AstPatField, AstPatFieldKind, AstPatKind,
            AstPatStructRest, AstPathPart, AstQualification, AstRangeExpr, AstRangeLimits,
            AstReturnTy, AstStmt, AstStmtKind, AstStmtLet, AstStructAnonField, AstStructKind,
            AstStructNamedField, AstStructRest, AstTraitClause, AstTraitClauseList,
            AstTraitImplClause, AstTraitOutlivesClause, AstTreePath, AstTreePathKind, AstTy,
            AstTyKind, AstTyOrRe, AstUnOpKind, AstVisibility, AstVisibilityKind, GroupDelimiter,
            Ident, Lifetime, OutlivesKind, Punct, StrLitKind, TokenCharLit, TokenGroup,
            TokenNumLit, TokenNumLitKind, TokenPunct, TokenStrLit, TokenStream, TokenTree,
        },
        defs2::{DefId, FnId, TypeAliasId},
    },
};
use std::{ops::ControlFlow, sync::Arc};

// === Token === //

pub trait AstVisitorToken<'ast> {
    type Break;

    fn visit_span(&mut self, span: &'ast mut Span) -> ControlFlow<Self::Break> {
        self.super_span(span)
    }

    fn super_span(&mut self, span: &'ast mut Span) -> ControlFlow<Self::Break> {
        _ = span;
        ControlFlow::Continue(())
    }

    fn visit_token_stream(&mut self, stream: &'ast mut TokenStream) -> ControlFlow<Self::Break> {
        self.super_token_stream(stream)
    }

    fn super_token_stream(&mut self, stream: &'ast mut TokenStream) -> ControlFlow<Self::Break> {
        for token in stream.tokens_mut() {
            self.visit_token_tree(token)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_token_tree(&mut self, token: &'ast mut TokenTree) -> ControlFlow<Self::Break> {
        self.super_token_tree(token)
    }

    fn super_token_tree(&mut self, token: &'ast mut TokenTree) -> ControlFlow<Self::Break> {
        match token {
            TokenTree::Group(group) => {
                self.visit_token_group(group)?;
            }
            TokenTree::Ident(ident) => {
                self.visit_ident(ident)?;
            }
            TokenTree::Lifetime(lifetime) => {
                self.visit_lifetime(lifetime)?;
            }
            TokenTree::Punct(punct) => {
                self.visit_punct(punct)?;
            }
            TokenTree::NumLit(lit) => {
                self.visit_num_lit(lit)?;
            }
            TokenTree::StrLit(lit) => {
                self.visit_str_lit(lit)?;
            }
            TokenTree::CharLit(lit) => {
                self.visit_char_lit(lit)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_token_group(&mut self, group: &'ast mut TokenGroup) -> ControlFlow<Self::Break> {
        self.super_token_group(group)
    }

    fn super_token_group(&mut self, group: &'ast mut TokenGroup) -> ControlFlow<Self::Break> {
        let TokenGroup {
            span,
            delimiter,
            tokens,
        } = group;

        self.visit_span(span)?;
        let _: GroupDelimiter = *delimiter;
        self.visit_token_stream(tokens)?;

        ControlFlow::Continue(())
    }

    fn visit_ident(&mut self, ident: &'ast mut Ident) -> ControlFlow<Self::Break> {
        self.super_ident(ident)
    }

    fn super_ident(&mut self, ident: &'ast mut Ident) -> ControlFlow<Self::Break> {
        let Ident { span, raw: _, text } = ident;

        self.visit_span(span)?;
        let _: Symbol = *text;

        ControlFlow::Continue(())
    }

    fn visit_opt_lifetime(
        &mut self,
        lifetime: &'ast mut Option<Lifetime>,
    ) -> ControlFlow<Self::Break> {
        if let Some(lifetime) = lifetime {
            self.visit_lifetime(lifetime)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_lifetime(&mut self, lifetime: &'ast mut Lifetime) -> ControlFlow<Self::Break> {
        self.super_lifetime(lifetime)
    }

    fn super_lifetime(&mut self, lifetime: &'ast mut Lifetime) -> ControlFlow<Self::Break> {
        let Lifetime { span, name } = lifetime;

        self.visit_span(span)?;
        let _: Symbol = *name;

        ControlFlow::Continue(())
    }

    fn visit_punct(&mut self, punct: &'ast mut TokenPunct) -> ControlFlow<Self::Break> {
        self.super_punct(punct)
    }

    fn super_punct(&mut self, punct: &'ast mut TokenPunct) -> ControlFlow<Self::Break> {
        let TokenPunct { span, ch, glued } = punct;

        self.visit_span(span)?;
        let _: Punct = *ch;
        let _: bool = *glued;

        ControlFlow::Continue(())
    }

    fn visit_num_lit(&mut self, lit: &'ast mut TokenNumLit) -> ControlFlow<Self::Break> {
        self.super_num_lit(lit)
    }

    fn super_num_lit(&mut self, lit: &'ast mut TokenNumLit) -> ControlFlow<Self::Break> {
        let TokenNumLit { span, kind } = lit;

        self.visit_span(span)?;
        let _: TokenNumLitKind = *kind;

        ControlFlow::Continue(())
    }

    fn visit_str_lit(&mut self, lit: &'ast mut TokenStrLit) -> ControlFlow<Self::Break> {
        self.super_str_lit(lit)
    }

    fn super_str_lit(&mut self, lit: &'ast mut TokenStrLit) -> ControlFlow<Self::Break> {
        let TokenStrLit { span, kind, value } = lit;

        self.visit_span(span)?;
        let _: StrLitKind = *kind;
        let _: Symbol = *value;

        ControlFlow::Continue(())
    }

    fn visit_char_lit(&mut self, lit: &'ast mut TokenCharLit) -> ControlFlow<Self::Break> {
        let TokenCharLit { span, value } = lit;

        self.visit_span(span)?;
        let _: char = *value;

        ControlFlow::Continue(())
    }
}

// === Signature === //

pub trait AstVisitorSignature<'ast>: AstVisitorToken<'ast> {
    fn visit_opt_mutability(
        &mut self,
        muta: &'ast mut AstOptMutability,
    ) -> ControlFlow<Self::Break> {
        self.super_opt_mutability(muta)
    }

    fn super_opt_mutability(
        &mut self,
        muta: &'ast mut AstOptMutability,
    ) -> ControlFlow<Self::Break> {
        match muta {
            AstOptMutability::Mut(span) => {
                self.visit_span(span)?;
            }
            AstOptMutability::Ref(span) => {
                self.visit_span(span)?;
            }
            AstOptMutability::Implicit => {
                // (fallthrough)
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_bare_path(&mut self, path: &'ast mut AstBarePath) -> ControlFlow<Self::Break> {
        self.super_bare_path(path)
    }

    fn super_bare_path(&mut self, path: &'ast mut AstBarePath) -> ControlFlow<Self::Break> {
        let AstBarePath { span, parts } = path;

        self.visit_span(span)?;

        for part in Arc::make_mut(parts) {
            self.visit_path_part(part)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_path_part(&mut self, part: &'ast mut AstPathPart) -> ControlFlow<Self::Break> {
        self.super_path_part(part)
    }

    fn super_path_part(&mut self, part: &'ast mut AstPathPart) -> ControlFlow<Self::Break> {
        self.visit_ident(part.raw_mut())?;

        ControlFlow::Continue(())
    }

    fn visit_paramed_path(&mut self, path: &'ast mut AstParamedPath) -> ControlFlow<Self::Break> {
        self.super_paramed_path(path)
    }

    fn super_paramed_path(&mut self, path: &'ast mut AstParamedPath) -> ControlFlow<Self::Break> {
        let AstParamedPath { span, segments } = path;

        self.visit_span(span)?;

        for segment in Arc::make_mut(segments) {
            self.visit_paramed_path_segment(segment)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_paramed_path_segment(
        &mut self,
        path: &'ast mut AstParamedPathSegment,
    ) -> ControlFlow<Self::Break> {
        self.super_paramed_path_segment(path)
    }

    fn super_paramed_path_segment(
        &mut self,
        path: &'ast mut AstParamedPathSegment,
    ) -> ControlFlow<Self::Break> {
        let AstParamedPathSegment { part, args } = path;

        self.visit_path_part(part)?;

        if let Some(args) = args {
            self.visit_generic_param_list(args)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_generic_param_list(
        &mut self,
        args: &'ast mut AstGenericParamList,
    ) -> ControlFlow<Self::Break> {
        self.super_generic_param_list(args)
    }

    fn super_generic_param_list(
        &mut self,
        args: &'ast mut AstGenericParamList,
    ) -> ControlFlow<Self::Break> {
        let AstGenericParamList { span, list } = args;

        self.visit_span(span)?;

        for param in list {
            self.visit_generic_param(param)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_generic_param(&mut self, args: &'ast mut AstGenericParam) -> ControlFlow<Self::Break> {
        self.super_generic_param(args)
    }

    fn super_generic_param(&mut self, args: &'ast mut AstGenericParam) -> ControlFlow<Self::Break> {
        let AstGenericParam { span, kind } = args;

        self.visit_span(span)?;
        self.visit_generic_param_kind(kind)?;

        ControlFlow::Continue(())
    }

    fn visit_generic_param_kind(
        &mut self,
        kind: &'ast mut AstGenericParamKind,
    ) -> ControlFlow<Self::Break> {
        self.super_generic_param_kind(kind)
    }

    fn super_generic_param_kind(
        &mut self,
        kind: &'ast mut AstGenericParamKind,
    ) -> ControlFlow<Self::Break> {
        match kind {
            AstGenericParamKind::PositionalTy(ty) => {
                self.visit_ty(ty)?;
            }
            AstGenericParamKind::PositionalRe(re) => {
                self.visit_lifetime(re)?;
            }
            AstGenericParamKind::InheritTy(name, clauses) => {
                self.visit_ident(name)?;
                self.visit_trait_clause_list(clauses)?;
            }
            AstGenericParamKind::InheritRe(re, clauses) => {
                self.visit_lifetime(re)?;
                self.visit_trait_clause_list(clauses)?;
            }
            AstGenericParamKind::TyEquals(name, ty) => {
                self.visit_ident(name)?;
                self.visit_ty(ty)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_trait_clause_list(
        &mut self,
        list: &'ast mut AstTraitClauseList,
    ) -> ControlFlow<Self::Break> {
        self.super_trait_clause_list(list)
    }

    fn super_trait_clause_list(
        &mut self,
        list: &'ast mut AstTraitClauseList,
    ) -> ControlFlow<Self::Break> {
        let AstTraitClauseList { span, clauses } = list;

        self.visit_span(span)?;

        for clause in clauses {
            match clause {
                Ok(clause) => {
                    self.visit_trait_clause(clause)?;
                }
                Err(err) => {
                    let _: ErrorGuaranteed = *err;
                }
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_trait_clause(&mut self, clause: &'ast mut AstTraitClause) -> ControlFlow<Self::Break> {
        self.super_trait_clause(clause)
    }

    fn super_trait_clause(&mut self, clause: &'ast mut AstTraitClause) -> ControlFlow<Self::Break> {
        match clause {
            AstTraitClause::Outlives(clause) => {
                self.visit_trait_outlives_clause(clause)?;
            }
            AstTraitClause::Trait(clause) => {
                self.visit_trait_impl_clause(clause)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_trait_outlives_clause(
        &mut self,
        clause: &'ast mut AstTraitOutlivesClause,
    ) -> ControlFlow<Self::Break> {
        self.super_trait_outlives_clause(clause)
    }

    fn super_trait_outlives_clause(
        &mut self,
        clause: &'ast mut AstTraitOutlivesClause,
    ) -> ControlFlow<Self::Break> {
        let AstTraitOutlivesClause { span, kind, other } = clause;

        self.visit_span(span)?;
        let _: OutlivesKind = *kind;
        self.visit_ty_or_re(other)?;

        ControlFlow::Continue(())
    }

    fn visit_trait_impl_clause(
        &mut self,
        clause: &'ast mut AstTraitImplClause,
    ) -> ControlFlow<Self::Break> {
        self.super_trait_impl_clause(clause)
    }

    fn super_trait_impl_clause(
        &mut self,
        clause: &'ast mut AstTraitImplClause,
    ) -> ControlFlow<Self::Break> {
        let AstTraitImplClause { span, binder, spec } = clause;

        self.visit_span(span)?;

        if let Some(binder) = binder {
            self.visit_hrtb_binder(binder)?;
        }

        self.visit_named_spec(spec)?;

        ControlFlow::Continue(())
    }

    fn visit_hrtb_binder(&mut self, binder: &'ast mut AstHrtbBinder) -> ControlFlow<Self::Break> {
        self.super_hrtb_binder(binder)
    }

    fn super_hrtb_binder(&mut self, binder: &'ast mut AstHrtbBinder) -> ControlFlow<Self::Break> {
        let AstHrtbBinder { span, params } = binder;

        self.visit_span(span)?;
        self.visit_generic_param_list(params)?;

        ControlFlow::Continue(())
    }

    fn visit_named_spec(&mut self, spec: &'ast mut AstNamedSpec) -> ControlFlow<Self::Break> {
        self.super_named_spec(spec)
    }

    fn super_named_spec(&mut self, spec: &'ast mut AstNamedSpec) -> ControlFlow<Self::Break> {
        let AstNamedSpec { span, path, params } = spec;

        self.visit_span(span)?;
        self.visit_bare_path(path)?;

        if let Some(params) = params {
            self.visit_generic_param_list(params)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_ty_or_re(&mut self, ty_or_re: &'ast mut AstTyOrRe) -> ControlFlow<Self::Break> {
        self.visit_ty_or_re(ty_or_re)
    }

    fn super_ty_or_re(&mut self, ty_or_re: &'ast mut AstTyOrRe) -> ControlFlow<Self::Break> {
        match ty_or_re {
            AstTyOrRe::Re(lt) => self.visit_lifetime(lt)?,
            AstTyOrRe::Ty(ty) => self.visit_ty(ty)?,
        }

        ControlFlow::Continue(())
    }

    fn visit_ty(&mut self, ty: &'ast mut AstTy) -> ControlFlow<Self::Break> {
        self.super_ty(ty)
    }

    fn super_ty(&mut self, ty: &'ast mut AstTy) -> ControlFlow<Self::Break> {
        let AstTy { span, kind } = ty;

        self.visit_span(span)?;

        match kind {
            AstTyKind::Name(path, params) => {
                self.visit_bare_path(path)?;

                if let Some(params) = params {
                    self.visit_generic_param_list(params)?;
                }
            }
            AstTyKind::Reference(lt, muta, ty) => {
                if let Some(lt) = lt {
                    self.visit_lifetime(lt)?;
                }

                self.visit_opt_mutability(muta)?;
                self.visit_ty(ty)?;
            }
            AstTyKind::Trait(lt, muta, clauses) => {
                if let Some(lt) = lt {
                    self.visit_lifetime(lt)?;
                }

                self.visit_opt_mutability(muta)?;
                self.visit_trait_clause_list(clauses)?;
            }
            AstTyKind::Paren(inner) => {
                self.visit_ty(inner)?;
            }
            AstTyKind::Tuple(elems) => {
                for item in elems {
                    self.visit_ty(item)?;
                }
            }
            AstTyKind::Project(target, spec, name) => {
                self.visit_ty(target)?;
                self.visit_named_spec(spec)?;
                self.visit_ident(name)?;
            }
            AstTyKind::This | AstTyKind::Infer | AstTyKind::Error(_) => {
                // (empty)
            }
        }

        ControlFlow::Continue(())
    }
}

// === AstVisitorItem === //

pub trait AstVisitorItem<'ast>: AstVisitorSignature<'ast> {
    fn visit_item_inner_fn_def(&mut self, ast: &'ast mut AstFnDef) -> ControlFlow<Self::Break>;

    fn visit_item(&mut self, item: &'ast mut AstItem) -> ControlFlow<Self::Break> {
        self.super_item(item)
    }

    fn super_item(&mut self, item: &'ast mut AstItem) -> ControlFlow<Self::Break> {
        match item {
            AstItem::Mod(item) => {
                self.visit_mod(item)?;
            }
            AstItem::Use(item) => {
                self.visit_use(item)?;
            }
            AstItem::Trait(item) => {
                self.visit_trait(item)?;
            }
            AstItem::Impl(item) => {
                self.visit_impl(item)?;
            }
            AstItem::Fn(item) => {
                self.visit_fn_item(item)?;
            }
            AstItem::Struct(item) => {
                self.visit_struct(item)?;
            }
            AstItem::Enum(item) => {
                self.visit_enum(item)?;
            }
            AstItem::TypeAlias(item) => {
                self.visit_type_alias(item)?;
            }
            AstItem::Error(item, _) => {
                self.visit_item_base(item)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_attrs(
        &mut self,
        attrs: impl IntoIterator<Item = &'ast mut AstAttribute>,
    ) -> ControlFlow<Self::Break> {
        for attr in attrs {
            self.visit_attr(attr)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_attr(&mut self, attr: &'ast mut AstAttribute) -> ControlFlow<Self::Break> {
        self.super_attr(attr)
    }

    fn super_attr(&mut self, attr: &'ast mut AstAttribute) -> ControlFlow<Self::Break> {
        let AstAttribute {
            span,
            is_inner,
            path,
            params,
        } = attr;

        self.visit_span(span)?;
        let _: bool = *is_inner;
        self.visit_bare_path(path)?;
        self.visit_token_group(params)?;

        ControlFlow::Continue(())
    }

    fn visit_visibility(&mut self, vis: &'ast mut AstVisibility) -> ControlFlow<Self::Break> {
        self.super_visibility(vis)
    }

    fn super_visibility(&mut self, vis: &'ast mut AstVisibility) -> ControlFlow<Self::Break> {
        let AstVisibility { span, kind } = vis;

        self.visit_span(span)?;

        match kind {
            AstVisibilityKind::Implicit | AstVisibilityKind::Priv | AstVisibilityKind::Pub => {
                // (empty)
            }
            AstVisibilityKind::PubIn(path) => {
                self.visit_bare_path(path)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_item_base(&mut self, item: &'ast mut AstItemBase) -> ControlFlow<Self::Break> {
        self.super_item_base(item)
    }

    fn super_item_base(&mut self, item: &'ast mut AstItemBase) -> ControlFlow<Self::Break> {
        let AstItemBase {
            span,
            outer_attrs,
            vis,
        } = item;

        self.visit_span(span)?;
        self.visit_attrs(outer_attrs)?;
        self.visit_visibility(vis)?;

        ControlFlow::Continue(())
    }

    fn visit_mod(&mut self, item: &'ast mut AstItemModule) -> ControlFlow<Self::Break> {
        self.super_mod(item)
    }

    fn super_mod(&mut self, item: &'ast mut AstItemModule) -> ControlFlow<Self::Break> {
        let AstItemModule {
            base,
            name,
            contents,
        } = item;

        self.visit_item_base(base)?;
        self.visit_ident(name)?;

        if let Some(contents) = contents {
            self.visit_mod_contents(contents)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_use(&mut self, item: &'ast mut AstItemUse) -> ControlFlow<Self::Break> {
        self.super_use(item)
    }

    fn super_use(&mut self, item: &'ast mut AstItemUse) -> ControlFlow<Self::Break> {
        let AstItemUse { base, path } = item;

        self.visit_item_base(base)?;
        self.visit_tree_path(path)?;

        ControlFlow::Continue(())
    }

    fn visit_tree_path(&mut self, path: &'ast mut AstTreePath) -> ControlFlow<Self::Break> {
        self.super_tree_path(path)
    }

    fn super_tree_path(&mut self, path: &'ast mut AstTreePath) -> ControlFlow<Self::Break> {
        let AstTreePath { span, base, kind } = path;

        self.visit_span(span)?;

        for part in Arc::make_mut(base) {
            self.visit_path_part(part)?;
        }

        match kind {
            AstTreePathKind::Direct(rename_to) => {
                if let Some(rename_to) = rename_to {
                    self.visit_ident(rename_to)?;
                }
            }
            AstTreePathKind::Wild(span) => {
                self.visit_span(span)?;
            }
            AstTreePathKind::Tree(paths) => {
                for path in paths {
                    self.visit_tree_path(path)?;
                }
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_mod_contents(
        &mut self,
        item: &'ast mut AstItemModuleContents,
    ) -> ControlFlow<Self::Break> {
        self.super_mod_contents(item)
    }

    fn super_mod_contents(
        &mut self,
        item: &'ast mut AstItemModuleContents,
    ) -> ControlFlow<Self::Break> {
        let AstItemModuleContents { inner_attrs, items } = item;

        self.visit_attrs(inner_attrs)?;

        for item in items {
            self.visit_item(item)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_trait(&mut self, item: &'ast mut AstItemTrait) -> ControlFlow<Self::Break> {
        self.super_trait(item)
    }

    fn super_trait(&mut self, item: &'ast mut AstItemTrait) -> ControlFlow<Self::Break> {
        let AstItemTrait {
            base,
            name,
            generics,
            inherits,
            body,
        } = item;

        self.visit_item_base(base)?;
        self.visit_ident(name)?;

        if let Some(generics) = generics {
            self.visit_generic_param_list(generics)?;
        }

        if let Some(inherits) = inherits {
            self.visit_trait_clause_list(inherits)?;
        }

        self.visit_impl_like_body(body)?;

        ControlFlow::Continue(())
    }

    fn visit_impl_like_body(
        &mut self,
        body: &'ast mut AstImplLikeBody,
    ) -> ControlFlow<Self::Break> {
        self.super_impl_like_body(body)
    }

    fn super_impl_like_body(
        &mut self,
        body: &'ast mut AstImplLikeBody,
    ) -> ControlFlow<Self::Break> {
        let AstImplLikeBody { span, members } = body;

        self.visit_span(span)?;

        for member in members {
            self.visit_impl_like_member(member)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_impl_like_member(
        &mut self,
        member: &'ast mut AstImplLikeMember,
    ) -> ControlFlow<Self::Break> {
        match member {
            AstImplLikeMember::Type(member) => {
                self.visit_impl_like_type_equals(member)?;
            }
            AstImplLikeMember::Fn(member) => {
                self.visit_impl_like_fn(member)?;
            }
            AstImplLikeMember::Error(base, err) => {
                self.visit_item_base(base)?;
                let _: ErrorGuaranteed = *err;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_impl_like_type_equals(
        &mut self,
        member: &'ast mut AstMaybeInline<AstItemTypeAlias, TypeAliasId>,
    ) -> ControlFlow<Self::Break> {
        self.super_impl_like_type_equals(member)
    }

    fn super_impl_like_type_equals(
        &mut self,
        member: &'ast mut AstMaybeInline<AstItemTypeAlias, TypeAliasId>,
    ) -> ControlFlow<Self::Break> {
        if let Some(member) = member.as_inline_mut() {
            self.visit_type_alias(member)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_impl_like_fn(
        &mut self,
        member: &'ast mut AstMaybeInline<AstItemFn, FnId>,
    ) -> ControlFlow<Self::Break> {
        self.super_impl_like_fn(member)
    }

    fn super_impl_like_fn(
        &mut self,
        member: &'ast mut AstMaybeInline<AstItemFn, FnId>,
    ) -> ControlFlow<Self::Break> {
        if let Some(member) = member.as_inline_mut() {
            self.visit_fn_item(member)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_impl(&mut self, item: &'ast mut AstItemImpl) -> ControlFlow<Self::Break> {
        self.super_impl(item)
    }

    fn super_impl(&mut self, item: &'ast mut AstItemImpl) -> ControlFlow<Self::Break> {
        let AstItemImpl {
            base,
            generics,
            first_ty,
            second_ty,
            body,
        } = item;

        self.visit_item_base(base)?;

        if let Some(generics) = generics {
            self.visit_generic_param_list(generics)?;
        }

        self.visit_ty(first_ty)?;

        if let Some(second_ty) = second_ty {
            self.visit_ty(second_ty)?;
        }

        self.visit_impl_like_body(body)?;

        ControlFlow::Continue(())
    }

    fn visit_fn_item(&mut self, item: &'ast mut AstItemFn) -> ControlFlow<Self::Break> {
        self.super_fn_item(item)
    }

    fn super_fn_item(&mut self, item: &'ast mut AstItemFn) -> ControlFlow<Self::Break> {
        let AstItemFn { base, def } = item;

        self.visit_item_base(base)?;
        self.visit_item_inner_fn_def(def)?;

        ControlFlow::Continue(())
    }

    fn visit_struct(&mut self, item: &'ast mut AstItemStruct) -> ControlFlow<Self::Break> {
        self.super_struct(item)
    }

    fn super_struct(&mut self, item: &'ast mut AstItemStruct) -> ControlFlow<Self::Break> {
        let AstItemStruct {
            base,
            name,
            generics,
            kind,
        } = item;

        self.visit_item_base(base)?;
        self.visit_ident(name)?;

        if let Some(generics) = generics {
            self.visit_generic_param_list(generics)?;
        }

        self.visit_struct_kind(kind)?;

        ControlFlow::Continue(())
    }

    fn visit_enum(&mut self, item: &'ast mut AstItemEnum) -> ControlFlow<Self::Break> {
        self.super_enum(item)
    }

    fn super_enum(&mut self, item: &'ast mut AstItemEnum) -> ControlFlow<Self::Break> {
        let AstItemEnum {
            base,
            name,
            generics,
            variants,
        } = item;

        self.visit_item_base(base)?;
        self.visit_ident(name)?;

        if let Some(generics) = generics {
            self.visit_generic_param_list(generics)?;
        }

        for variant in variants {
            self.visit_enum_variant(variant)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_enum_variant(
        &mut self,
        variant: &'ast mut AstEnumVariant,
    ) -> ControlFlow<Self::Break> {
        self.super_enum_variant(variant)
    }

    fn super_enum_variant(
        &mut self,
        variant: &'ast mut AstEnumVariant,
    ) -> ControlFlow<Self::Break> {
        let AstEnumVariant { span, name, kind } = variant;

        self.visit_span(span)?;
        self.visit_ident(name)?;
        self.visit_struct_kind(kind)?;

        ControlFlow::Continue(())
    }

    fn visit_struct_kind(&mut self, kind: &'ast mut AstStructKind) -> ControlFlow<Self::Break> {
        self.super_struct_kind(kind)
    }

    fn super_struct_kind(&mut self, kind: &'ast mut AstStructKind) -> ControlFlow<Self::Break> {
        match kind {
            AstStructKind::Unit => {
                // (empty)
            }
            AstStructKind::Tuple(fields) => {
                for field in fields {
                    self.visit_anon_struct_def_field(field)?;
                }
            }
            AstStructKind::Struct(fields) => {
                for field in fields {
                    self.visit_named_struct_def_field(field)?;
                }
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_anon_struct_def_field(
        &mut self,
        field: &'ast mut AstStructAnonField,
    ) -> ControlFlow<Self::Break> {
        self.super_anon_struct_def_field(field)
    }

    fn super_anon_struct_def_field(
        &mut self,
        field: &'ast mut AstStructAnonField,
    ) -> ControlFlow<Self::Break> {
        let AstStructAnonField { span, vis, ty } = field;

        self.visit_span(span)?;
        self.visit_visibility(vis)?;
        self.visit_ty(ty)?;

        ControlFlow::Continue(())
    }

    fn visit_named_struct_def_field(
        &mut self,
        field: &'ast mut AstStructNamedField,
    ) -> ControlFlow<Self::Break> {
        self.super_named_struct_def_field(field)
    }

    fn super_named_struct_def_field(
        &mut self,
        field: &'ast mut AstStructNamedField,
    ) -> ControlFlow<Self::Break> {
        let AstStructNamedField {
            span,
            vis,
            name,
            ty,
        } = field;

        self.visit_span(span)?;
        self.visit_visibility(vis)?;
        self.visit_ident(name)?;
        self.visit_ty(ty)?;

        ControlFlow::Continue(())
    }

    fn visit_type_alias(&mut self, item: &'ast mut AstItemTypeAlias) -> ControlFlow<Self::Break> {
        self.super_type_alias(item)
    }

    fn super_type_alias(&mut self, item: &'ast mut AstItemTypeAlias) -> ControlFlow<Self::Break> {
        let AstItemTypeAlias {
            base,
            name,
            generics,
            body,
        } = item;

        self.visit_item_base(base)?;
        self.visit_ident(name)?;

        if let Some(generics) = generics {
            self.visit_generic_param_list(generics)?;
        }

        self.visit_type_alias_body(body)?;

        ControlFlow::Continue(())
    }

    fn visit_type_alias_body(
        &mut self,
        body: &'ast mut AstItemTypeAliasBody,
    ) -> ControlFlow<Self::Break> {
        self.super_type_alias_body(body)
    }

    fn super_type_alias_body(
        &mut self,
        body: &'ast mut AstItemTypeAliasBody,
    ) -> ControlFlow<Self::Break> {
        match body {
            AstItemTypeAliasBody::Equals(ty) => {
                self.visit_ty(ty)?;
            }
            AstItemTypeAliasBody::Inherits(clauses) => {
                self.visit_trait_clause_list(clauses)?;
            }
            AstItemTypeAliasBody::Error(_) => {
                // (empty)
            }
        }

        ControlFlow::Continue(())
    }
}

// === AstVisitorExpr === //

pub trait AstVisitorFunc<'ast>: AstVisitorSignature<'ast> {
    fn visit_block_inner_item(
        &mut self,
        item: &'ast mut AstMaybeInline<AstItem, DefId>,
    ) -> ControlFlow<Self::Break>;

    fn visit_fn_def_entirely(&mut self, def: &'ast mut AstFnDef) -> ControlFlow<Self::Break> {
        self.super_fn_def_entirely(def)
    }

    fn super_fn_def_entirely(&mut self, def: &'ast mut AstFnDef) -> ControlFlow<Self::Break> {
        let AstFnDef {
            span,
            name,
            generics,
            args,
            ret_ty,
            body,
        } = def;

        self.visit_span(span)?;
        self.visit_ident(name)?;

        if let Some(generics) = generics {
            self.visit_generic_param_list(generics)?;
        }

        for arg in args {
            self.visit_fn_arg(arg)?;
        }

        self.visit_fn_return(ret_ty)?;

        if let Some(body) = body {
            self.visit_expr(body)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_fn_arg(&mut self, arg: &'ast mut AstFnArg) -> ControlFlow<Self::Break> {
        self.super_fn_arg(arg)
    }

    fn super_fn_arg(&mut self, arg: &'ast mut AstFnArg) -> ControlFlow<Self::Break> {
        let AstFnArg { span, pat, ty } = arg;

        self.visit_span(span)?;
        self.visit_pat(pat)?;
        self.visit_ty(ty)?;

        ControlFlow::Continue(())
    }

    fn visit_fn_return(&mut self, ret: &'ast mut AstReturnTy) -> ControlFlow<Self::Break> {
        self.super_fn_return(ret)
    }

    fn super_fn_return(&mut self, ret: &'ast mut AstReturnTy) -> ControlFlow<Self::Break> {
        match ret {
            AstReturnTy::Omitted => {
                // (empty)
            }
            AstReturnTy::Present(ty) => {
                self.visit_ty(ty)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_lit(&mut self, lit: &'ast mut AstLit) -> ControlFlow<Self::Break> {
        self.super_lit(lit)
    }

    fn super_lit(&mut self, lit: &'ast mut AstLit) -> ControlFlow<Self::Break> {
        match lit {
            AstLit::Number(lit) => self.visit_num_lit(lit),
            AstLit::Char(lit) => self.visit_char_lit(lit),
            AstLit::String(lit) => self.visit_str_lit(lit),
            AstLit::Bool(lit) => self.visit_lit_bool(lit),
        }
    }

    fn visit_lit_bool(&mut self, lit: &'ast mut AstBoolLit) -> ControlFlow<Self::Break> {
        self.super_lit_bool(lit)
    }

    fn super_lit_bool(&mut self, lit: &'ast mut AstBoolLit) -> ControlFlow<Self::Break> {
        let AstBoolLit { span, value: _ } = lit;

        self.visit_span(span)?;

        ControlFlow::Continue(())
    }

    fn visit_exprs(
        &mut self,
        exprs: impl IntoIterator<Item = &'ast mut AstExpr>,
    ) -> ControlFlow<Self::Break> {
        for expr in exprs {
            self.visit_expr(expr)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_expr(&mut self, expr: &'ast mut AstExpr) -> ControlFlow<Self::Break> {
        self.super_expr(expr)
    }

    fn super_expr(&mut self, expr: &'ast mut AstExpr) -> ControlFlow<Self::Break> {
        let AstExpr { span, kind } = expr;

        self.visit_span(span)?;

        match kind {
            AstExprKind::Array(elems) => {
                self.visit_exprs(elems)?;
            }
            AstExprKind::Call(callee, args) => {
                self.visit_expr(callee)?;
                self.visit_exprs(args)?;
            }
            AstExprKind::GenericMethodCall {
                target,
                method: _,
                generics: _,
                args,
            } => {
                self.visit_expr(target)?;
                self.visit_exprs(args)?;
            }
            AstExprKind::Paren(expr) => {
                self.visit_expr(expr)?;
            }
            AstExprKind::Tuple(elems) => {
                self.visit_exprs(elems)?;
            }
            AstExprKind::Binary(op, lhs, rhs) => {
                self.visit_bin_op(op)?;
                self.visit_expr(lhs)?;
                self.visit_expr(rhs)?;
            }
            AstExprKind::Unary(op, expr) => {
                let _: AstUnOpKind = *op;
                self.visit_expr(expr)?;
            }
            AstExprKind::Lit(lit) => {
                self.visit_lit(lit)?;
            }
            AstExprKind::Cast(expr, ty) => {
                self.visit_expr(expr)?;
                self.visit_ty(ty)?;
            }
            AstExprKind::Use(expr) => {
                self.visit_expr(expr)?;
            }
            AstExprKind::Let(pat, expr, span) => {
                self.visit_pat(pat)?;
                self.visit_expr(expr)?;
                self.visit_span(span)?;
            }
            AstExprKind::If {
                cond,
                truthy,
                falsy,
            } => {
                self.visit_expr(cond)?;
                self.visit_block(truthy)?;
                self.visit_exprs(falsy.as_deref_mut())?;
            }
            AstExprKind::While { cond, block, label } => {
                self.visit_expr(cond)?;
                self.visit_block(block)?;
                self.visit_opt_lifetime(label)?;
            }
            AstExprKind::ForLoop {
                pat,
                iter,
                body,
                label,
            } => {
                self.visit_pat(pat)?;
                self.visit_expr(iter)?;
                self.visit_block(body)?;
                self.visit_opt_lifetime(label)?;
            }
            AstExprKind::Loop(body, label) => {
                self.visit_block(body)?;
                self.visit_opt_lifetime(label)?;
            }
            AstExprKind::Match(scrutinee, arms) => {
                self.visit_expr(scrutinee)?;

                for arm in arms {
                    self.visit_match_arm(arm)?;
                }
            }
            AstExprKind::Block(block, label) => {
                self.visit_block(block)?;
                self.visit_opt_lifetime(label)?;
            }
            AstExprKind::Assign(lhs, rhs) => {
                self.visit_expr(lhs)?;
                self.visit_expr(rhs)?;
            }
            AstExprKind::AssignOp(kind, lhs, rhs) => {
                let _: AstAssignOpKind = *kind;
                self.visit_expr(lhs)?;
                self.visit_expr(rhs)?;
            }
            AstExprKind::Field(expr, name) => {
                self.visit_expr(expr)?;
                self.visit_ident(name)?;
            }
            AstExprKind::Index(expr, index) => {
                self.visit_expr(expr)?;
                self.visit_expr(index)?;
            }
            AstExprKind::Range(expr) => {
                self.visit_range_expr(expr)?;
            }
            AstExprKind::Path(path) => {
                self.visit_expr_path(path)?;
            }
            AstExprKind::AddrOf(muta, expr) => {
                self.visit_opt_mutability(muta)?;
                self.visit_expr(expr)?;
            }
            AstExprKind::Break(label, expr) => {
                self.visit_opt_lifetime(label)?;
                self.visit_exprs(expr.as_deref_mut())?;
            }
            AstExprKind::Continue(label) => {
                self.visit_opt_lifetime(label)?;
            }
            AstExprKind::Return(expr) => {
                self.visit_exprs(expr.as_deref_mut())?;
            }
            AstExprKind::Struct(path, fields, rest) => {
                self.visit_expr_path(path)?;

                for field in fields {
                    self.visit_expr_adt_field(field)?;
                }

                self.visit_expr_adt_rest(rest)?;
            }
            AstExprKind::Error(_) | AstExprKind::Underscore => {
                // (empty)
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_range_expr(&mut self, expr: &'ast mut AstRangeExpr) -> ControlFlow<Self::Break> {
        let AstRangeExpr { low, high, limits } = expr;

        let _: AstRangeLimits = *limits;
        self.visit_exprs(low.as_deref_mut())?;
        self.visit_exprs(high.as_deref_mut())?;

        ControlFlow::Continue(())
    }

    fn visit_expr_path(&mut self, path: &'ast mut AstExprPath) -> ControlFlow<Self::Break> {
        self.super_expr_path(path)
    }

    fn super_expr_path(&mut self, path: &'ast mut AstExprPath) -> ControlFlow<Self::Break> {
        let AstExprPath { span, kind } = path;

        self.visit_span(span)?;

        match kind {
            AstExprPathKind::Bare(path) => {
                self.visit_paramed_path(path)?;
            }
            AstExprPathKind::SelfTy(span, path) => {
                self.visit_span(span)?;

                if let Some(path) = path {
                    self.visit_paramed_path(path)?;
                }
            }
            AstExprPathKind::Qualified(qual, path) => {
                self.visit_path_qual(qual)?;
                self.visit_paramed_path(path)?;
            }
            AstExprPathKind::Error(_) => {
                // (empty)
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_path_qual(&mut self, qual: &'ast mut AstQualification) -> ControlFlow<Self::Break> {
        self.super_path_qual(qual)
    }

    fn super_path_qual(&mut self, qual: &'ast mut AstQualification) -> ControlFlow<Self::Break> {
        let AstQualification {
            span,
            self_ty,
            as_trait,
        } = qual;

        self.visit_span(span)?;
        self.visit_ty(self_ty)?;

        if let Some(as_trait) = as_trait {
            self.visit_ty(as_trait)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_block(&mut self, block: &'ast mut AstBlock) -> ControlFlow<Self::Break> {
        self.super_block(block)
    }

    fn super_block(&mut self, block: &'ast mut AstBlock) -> ControlFlow<Self::Break> {
        let AstBlock {
            span,
            stmts,
            last_expr,
        } = block;

        self.visit_span(span)?;

        for stmt in stmts {
            self.visit_stmt(stmt)?;
        }

        self.visit_exprs(last_expr.as_mut())?;

        ControlFlow::Continue(())
    }

    fn visit_bin_op(&mut self, op: &'ast mut AstBinOpSpanned) -> ControlFlow<Self::Break> {
        let AstBinOpSpanned { span, kind: _ } = op;

        self.visit_span(span)?;

        ControlFlow::Continue(())
    }

    fn visit_expr_adt_field(&mut self, field: &'ast mut AstExprField) -> ControlFlow<Self::Break> {
        self.super_expr_adt_field(field)
    }

    fn super_expr_adt_field(&mut self, field: &'ast mut AstExprField) -> ControlFlow<Self::Break> {
        let AstExprField { name, expr } = field;

        self.visit_ident(name)?;
        self.visit_exprs(expr.as_deref_mut())?;

        ControlFlow::Continue(())
    }

    fn visit_expr_adt_rest(&mut self, rest: &'ast mut AstStructRest) -> ControlFlow<Self::Break> {
        self.super_expr_adt_rest(rest)
    }

    fn super_expr_adt_rest(&mut self, rest: &'ast mut AstStructRest) -> ControlFlow<Self::Break> {
        match rest {
            AstStructRest::Base(expr) => {
                self.visit_expr(expr)?;
            }
            AstStructRest::Rest(span) => {
                self.visit_span(span)?;
            }
            AstStructRest::None => {
                // (empty)
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_match_arm(&mut self, arm: &'ast mut AstMatchArm) -> ControlFlow<Self::Break> {
        self.super_match_arm(arm)
    }

    fn super_match_arm(&mut self, arm: &'ast mut AstMatchArm) -> ControlFlow<Self::Break> {
        let AstMatchArm {
            span,
            pat,
            guard,
            body,
        } = arm;

        self.visit_span(span)?;
        self.visit_pat(pat)?;
        self.visit_exprs(guard.as_deref_mut())?;
        self.visit_expr(body)?;

        ControlFlow::Continue(())
    }

    fn visit_pats(
        &mut self,
        pats: impl IntoIterator<Item = &'ast mut AstPat>,
    ) -> ControlFlow<Self::Break> {
        for pat in pats {
            self.visit_pat(pat)?;
        }

        ControlFlow::Continue(())
    }

    fn visit_pat(&mut self, pat: &'ast mut AstPat) -> ControlFlow<Self::Break> {
        self.super_pat(pat)
    }

    fn super_pat(&mut self, pat: &'ast mut AstPat) -> ControlFlow<Self::Break> {
        let AstPat { span, kind } = pat;

        self.visit_span(span)?;

        match kind {
            AstPatKind::Hole => {
                // (empty)
            }
            AstPatKind::Path {
                binding_mode,
                path,
                and_bind,
            } => {
                self.visit_pat_binding_mode(binding_mode)?;
                self.visit_expr_path(path)?;
                self.visit_pats(and_bind.as_deref_mut())?;
            }
            AstPatKind::PathAndBrace(path, fields, rest) => {
                self.visit_expr_path(path)?;

                for field in fields {
                    self.visit_pat_field(field)?;
                }

                self.visit_pat_brace_rest(rest)?;
            }
            AstPatKind::PathAndParen(path, fields) => {
                self.visit_expr_path(path)?;
                self.visit_pats(fields)?;
            }
            AstPatKind::Or(options) => {
                self.visit_pats(options)?;
            }
            AstPatKind::Tuple(elems) => {
                self.visit_pats(elems)?;
            }
            AstPatKind::Ref(muta, pat) => {
                self.visit_opt_mutability(muta)?;
                self.visit_pat(pat)?;
            }
            AstPatKind::Slice(elems) => {
                self.visit_pats(elems)?;
            }
            AstPatKind::Paren(pat) => {
                self.visit_pat(pat)?;
            }
            AstPatKind::Range(expr) => {
                self.visit_range_expr(expr)?;
            }
            AstPatKind::Lit(expr) => {
                self.visit_expr(expr)?;
            }
            AstPatKind::Rest | AstPatKind::Error(_) => {
                // (empty)
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_pat_binding_mode(
        &mut self,
        mode: &'ast mut AstBindingMode,
    ) -> ControlFlow<Self::Break> {
        self.super_pat_binding_mode(mode)
    }

    fn super_pat_binding_mode(
        &mut self,
        mode: &'ast mut AstBindingMode,
    ) -> ControlFlow<Self::Break> {
        let AstBindingMode { by_ref, local_muta } = mode;

        self.visit_opt_mutability(by_ref)?;
        self.visit_opt_mutability(local_muta)?;

        ControlFlow::Continue(())
    }

    fn visit_pat_field(&mut self, field: &'ast mut AstPatField) -> ControlFlow<Self::Break> {
        self.super_pat_field(field)
    }

    fn super_pat_field(&mut self, field: &'ast mut AstPatField) -> ControlFlow<Self::Break> {
        let AstPatField { span, name, kind } = field;

        self.visit_span(span)?;
        self.visit_ident(name)?;

        match kind {
            AstPatFieldKind::Bare(muta) => {
                self.visit_opt_mutability(muta)?;
            }
            AstPatFieldKind::WithPat(pat) => {
                self.visit_pat(pat)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_pat_brace_rest(
        &mut self,
        rest: &'ast mut AstPatStructRest,
    ) -> ControlFlow<Self::Break> {
        self.super_pat_brace_rest(rest)
    }

    fn super_pat_brace_rest(
        &mut self,
        rest: &'ast mut AstPatStructRest,
    ) -> ControlFlow<Self::Break> {
        match rest {
            AstPatStructRest::Rest(span) => {
                self.visit_span(span)?;
            }
            AstPatStructRest::None => {
                // (empty)
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_stmt(&mut self, stmt: &'ast mut AstStmt) -> ControlFlow<Self::Break> {
        self.super_stmt(stmt)
    }

    fn super_stmt(&mut self, stmt: &'ast mut AstStmt) -> ControlFlow<Self::Break> {
        let AstStmt { span, kind } = stmt;

        self.visit_span(span)?;

        match kind {
            AstStmtKind::Expr(expr) => {
                self.visit_expr(expr)?;
            }
            AstStmtKind::Let(let_stmt) => {
                self.visit_let_stmt(let_stmt)?;
            }
            AstStmtKind::Item(item) => {
                self.visit_block_inner_item(item)?;
            }
        }

        ControlFlow::Continue(())
    }

    fn visit_let_stmt(&mut self, stmt: &'ast mut AstStmtLet) -> ControlFlow<Self::Break> {
        self.visit_let_stmt(stmt)
    }

    fn super_let_stmt(&mut self, stmt: &'ast mut AstStmtLet) -> ControlFlow<Self::Break> {
        let AstStmtLet {
            pat,
            ascription,
            init,
            else_clause,
        } = stmt;

        self.visit_pat(pat)?;

        if let Some(ascription) = ascription {
            self.visit_ty(ascription)?;
        }

        self.visit_exprs(init.as_deref_mut())?;

        if let Some(else_clause) = else_clause {
            self.visit_block(else_clause)?;
        }

        ControlFlow::Continue(())
    }
}
