use crate::{
    base::{ErrorGuaranteed, Span},
    parse::{
        ast::{
            AstAttribute, AstFnDef, AstGenericParamList, AstTraitClauseList, AstTreePath, AstTy,
            AstVisibility,
        },
        token::Ident,
    },
};

// === Item === //

#[derive(Debug, Clone, SalsaValue)]
pub enum AstItem<'db> {
    Mod(AstItemModule<'db>),
    Use(AstItemUse<'db>),
    Trait(AstItemTrait<'db>),
    Impl(AstItemImpl<'db>),
    Fn(AstItemFn<'db>),
    Struct(AstItemStruct<'db>),
    Enum(AstItemEnum<'db>),
    TypeAlias(AstItemTypeAlias<'db>),
    Error(AstItemBase<'db>, ErrorGuaranteed),
}

impl<'db> AstItem<'db> {
    pub fn base(&self) -> &AstItemBase<'db> {
        let (AstItem::Mod(AstItemModule { base, .. })
        | AstItem::Use(AstItemUse { base, .. })
        | AstItem::Trait(AstItemTrait { base, .. })
        | AstItem::Impl(AstItemImpl { base, .. })
        | AstItem::Fn(AstItemFn { base, .. })
        | AstItem::Struct(AstItemStruct { base, .. })
        | AstItem::Enum(AstItemEnum { base, .. })
        | AstItem::TypeAlias(AstItemTypeAlias { base, .. })
        | AstItem::Error(base, ..)) = self;

        base
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemBase<'db> {
    pub span: Span<'db>,
    pub outer_attrs: Vec<AstAttribute<'db>>,
    pub vis: AstVisibility<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemModule<'db> {
    pub base: AstItemBase<'db>,
    pub name: Ident<'db>,
    pub contents: Option<AstItemModuleContents<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemModuleContents<'db> {
    pub inner_attrs: Vec<AstAttribute<'db>>,
    pub items: Vec<AstItem<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemUse<'db> {
    pub base: AstItemBase<'db>,
    pub path: AstTreePath<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemTypeAlias<'db> {
    pub base: AstItemBase<'db>,
    pub name: Ident<'db>,
    pub generics: Option<AstGenericParamList<'db>>,
    pub body: Box<AstTy<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemTrait<'db> {
    pub base: AstItemBase<'db>,
    pub name: Ident<'db>,
    pub generics: Option<AstGenericParamList<'db>>,
    pub inherits: Option<AstTraitClauseList<'db>>,
    pub body: AstImplLikeBody<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemImpl<'db> {
    pub base: AstItemBase<'db>,
    pub generics: Option<AstGenericParamList<'db>>,
    pub first_ty: AstTy<'db>,
    pub second_ty: Option<AstTy<'db>>,
    pub body: AstImplLikeBody<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemFn<'db> {
    pub base: AstItemBase<'db>,
    pub def: AstFnDef<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemStruct<'db> {
    pub base: AstItemBase<'db>,
    pub name: Ident<'db>,
    pub generics: Option<AstGenericParamList<'db>>,
    pub kind: AstStructKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstStructKind<'db> {
    Unit,
    Tuple(Vec<AstStructAnonField<'db>>),
    Struct(Vec<AstStructNamedField<'db>>),
}

impl<'db> AstStructKind<'db> {
    pub fn needs_semi(&self) -> bool {
        match self {
            AstStructKind::Unit => true,
            AstStructKind::Tuple(..) => true,
            AstStructKind::Struct(..) => false,
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstStructAnonField<'db> {
    pub span: Span<'db>,
    pub vis: AstVisibility<'db>,
    pub ty: AstTy<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstStructNamedField<'db> {
    pub span: Span<'db>,
    pub vis: AstVisibility<'db>,
    pub name: Ident<'db>,
    pub ty: AstTy<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstItemEnum<'db> {
    pub base: AstItemBase<'db>,
    pub name: Ident<'db>,
    pub generics: Option<AstGenericParamList<'db>>,
    pub variants: Vec<AstEnumVariant<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstEnumVariant<'db> {
    pub span: Span<'db>,
    pub name: Ident<'db>,
    pub kind: AstStructKind<'db>,
}

// === Impl-like Bodies === //

#[derive(Debug, Clone, SalsaValue)]
pub struct AstImplLikeBody<'db> {
    pub span: Span<'db>,
    pub members: Vec<AstImplLikeMember<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstImplLikeMember<'db> {
    pub span: Span<'db>,
    pub attrs: Vec<AstAttribute<'db>>,
    pub vis: AstVisibility<'db>,
    pub kind: AstImplLikeMemberKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstImplLikeMemberKind<'db> {
    TypeEquals(Ident<'db>, AstTy<'db>),
    TypeInherits(Ident<'db>, AstTraitClauseList<'db>),
    Fn(AstFnDef<'db>),
    Error(ErrorGuaranteed),
}
