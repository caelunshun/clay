use crate::{
    base::{ErrorGuaranteed, Span},
    syntax::{
        ast::{
            AstAttribute, AstFnDef, AstGenericParamList, AstTraitClauseList, AstTreePath, AstTy,
            AstVisibility, Ident,
        },
        defs2::{BuilderDefId, DefItemId},
    },
};

// === Item === //

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum AstItem {
    Inline(Box<AstItemInline>),
    WipExtern(AstItemWipExtern),
    Extern(AstItemExtern),
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum AstItemInline {
    Mod(AstItemModule),
    Use(AstItemUse),
    Trait(AstItemTrait),
    Impl(AstItemImpl),
    Fn(AstItemFn),
    Struct(AstItemStruct),
    Enum(AstItemEnum),
    TypeAlias(AstItemTypeAlias),
    Error(AstItemBase, ErrorGuaranteed),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstItemWipExtern {
    Def(BuilderDefId),
    Use,
    Error(ErrorGuaranteed),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstItemExtern {
    Def(DefItemId),
    Use,
    Error(ErrorGuaranteed),
}

impl AstItemInline {
    pub fn base(&self) -> &AstItemBase {
        let (AstItemInline::Mod(AstItemModule { base, .. })
        | AstItemInline::Use(AstItemUse { base, .. })
        | AstItemInline::Trait(AstItemTrait { base, .. })
        | AstItemInline::Impl(AstItemImpl { base, .. })
        | AstItemInline::Fn(AstItemFn { base, .. })
        | AstItemInline::Struct(AstItemStruct { base, .. })
        | AstItemInline::Enum(AstItemEnum { base, .. })
        | AstItemInline::TypeAlias(AstItemTypeAlias { base, .. })
        | AstItemInline::Error(base, ..)) = self;

        base
    }
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemBase {
    pub span: Span,
    pub outer_attrs: Vec<AstAttribute>,
    pub vis: AstVisibility,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemModule {
    pub base: AstItemBase,
    pub name: Ident,
    pub contents: Option<AstItemContainer>,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemContainer {
    pub inner_attrs: Vec<AstAttribute>,
    pub items: Vec<AstItem>,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemUse {
    pub base: AstItemBase,
    pub path: AstTreePath,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemTypeAlias {
    pub base: AstItemBase,
    pub name: Ident,
    pub generics: Option<AstGenericParamList>,
    pub body: AstItemTypeAliasBody,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum AstItemTypeAliasBody {
    Equals(Box<AstTy>),
    Inherits(Box<AstTraitClauseList>),
    Error(ErrorGuaranteed),
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemTrait {
    pub base: AstItemBase,
    pub name: Ident,
    pub generics: Option<AstGenericParamList>,
    pub inherits: Option<AstTraitClauseList>,
    pub body: AstItemContainer,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemImpl {
    pub base: AstItemBase,
    pub generics: Option<AstGenericParamList>,
    pub first_ty: AstTy,
    pub second_ty: Option<AstTy>,
    pub body: AstItemContainer,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemFn {
    pub base: AstItemBase,
    pub def: AstFnDef,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemStruct {
    pub base: AstItemBase,
    pub name: Ident,
    pub generics: Option<AstGenericParamList>,
    pub kind: AstStructKind,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum AstStructKind {
    Unit,
    Tuple(Vec<AstStructAnonField>),
    Struct(Vec<AstStructNamedField>),
}

impl AstStructKind {
    pub fn needs_semi(&self) -> bool {
        match self {
            AstStructKind::Unit => true,
            AstStructKind::Tuple(..) => true,
            AstStructKind::Struct(..) => false,
        }
    }
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstStructAnonField {
    pub span: Span,
    pub vis: AstVisibility,
    pub ty: AstTy,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstStructNamedField {
    pub span: Span,
    pub vis: AstVisibility,
    pub name: Ident,
    pub ty: AstTy,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstItemEnum {
    pub base: AstItemBase,
    pub name: Ident,
    pub generics: Option<AstGenericParamList>,
    pub variants: Vec<AstEnumVariant>,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstEnumVariant {
    pub span: Span,
    pub name: Ident,
    pub kind: AstStructKind,
}
