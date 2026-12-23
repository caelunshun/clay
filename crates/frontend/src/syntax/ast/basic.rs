use crate::{
    base::{HasSpan, Span, Symbol},
    kw, punct,
    syntax::{
        ast::{AstGenericParamList, Ident, Keyword, Lifetime, Punct, TokenGroup},
        types::Mutability,
    },
    utils::mem::Handle,
};
use std::{mem, sync::Arc};

// === MaybeInline === //

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum AstMaybeInline<T, D> {
    Inline(Box<T>),
    Extern(D),
    ExternStillUninit,
}

impl<T, D> AstMaybeInline<T, D> {
    pub fn as_inline(&self) -> Option<&T> {
        if let AstMaybeInline::Inline(inner) = self {
            Some(inner)
        } else {
            None
        }
    }

    pub fn expect_inline(&self) -> &T {
        self.as_inline().expect("not inline")
    }

    pub fn as_inline_mut(&mut self) -> Option<&mut T> {
        if let AstMaybeInline::Inline(inner) = self {
            Some(inner)
        } else {
            None
        }
    }

    pub fn expect_inline_mut(&mut self) -> &mut T {
        self.as_inline_mut().expect("not inline")
    }

    pub fn expect_extern(&self) -> D
    where
        D: Handle,
    {
        match self {
            AstMaybeInline::Inline(_) => panic!("still inline"),
            AstMaybeInline::Extern(value) => *value,
            AstMaybeInline::ExternStillUninit => panic!("not yet initialized"),
        }
    }

    pub fn yoink(&mut self) -> Box<T> {
        match mem::replace(self, AstMaybeInline::ExternStillUninit) {
            AstMaybeInline::Inline(value) => value,
            _ => panic!("already yoinked"),
        }
    }

    pub fn resolve(&mut self, def: D) {
        assert!(
            matches!(self, AstMaybeInline::ExternStillUninit),
            "already resolved or never yoinked"
        );

        *self = AstMaybeInline::Extern(def);
    }
}

// === Attributes === //

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstAttribute {
    pub span: Span,
    pub is_inner: bool,
    pub path: AstBarePath,
    pub params: TokenGroup,
}

// === Paths === //

// Bare
#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstBarePath {
    pub span: Span,
    pub parts: Arc<[AstPathPart]>,
}

impl AstBarePath {
    pub fn as_singleton(&self) -> Option<AstPathPart> {
        self.parts
            .first()
            .copied()
            .filter(|_| self.parts.len() == 1)
    }

    pub fn as_ident(&self) -> Option<Ident> {
        self.as_singleton().and_then(|v| v.ident())
    }

    pub fn as_symbol(&self) -> Option<Symbol> {
        self.as_ident().map(|v| v.text)
    }
}

// Tree
#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstTreePath {
    pub span: Span,
    pub base: Arc<[AstPathPart]>,
    pub kind: AstTreePathKind,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum AstTreePathKind {
    Direct(Option<Ident>),
    Wild(Span),
    Tree(Vec<AstTreePath>),
}

// Paramed
#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstParamedPath {
    pub span: Span,
    pub segments: Arc<[AstParamedPathSegment]>,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstParamedPathSegment {
    pub part: AstPathPart,
    pub args: Option<Box<AstGenericParamList>>,
}

// Part
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct AstPathPart {
    raw: Ident,
}

impl HasSpan for AstPathPart {
    fn span(&self) -> Span {
        self.raw.span
    }
}

impl AstPathPart {
    pub fn wrap_raw(raw: Ident) -> Self {
        Self { raw }
    }

    pub fn new_ident(mut ident: Ident) -> Self {
        if Self::wrap_raw(ident).keyword().is_some() {
            ident.raw = true;
        }

        Self::wrap_raw(ident)
    }

    pub fn raw(self) -> Ident {
        self.raw
    }

    pub fn raw_mut(&mut self) -> &mut Ident {
        &mut self.raw
    }

    pub fn kind(self) -> AstPathPartKind {
        if self.raw.matches_kw(kw!("crate")) {
            return AstPathPartKind::Keyword(self.raw.span, AstPathPartKw::Crate);
        }

        if self.raw.matches_kw(kw!("super")) {
            return AstPathPartKind::Keyword(self.raw.span, AstPathPartKw::Super);
        }

        if self.raw.matches_kw(kw!("self")) {
            return AstPathPartKind::Keyword(self.raw.span, AstPathPartKw::Self_);
        }

        AstPathPartKind::Regular(self.raw)
    }

    pub fn keyword(self) -> Option<AstPathPartKw> {
        self.kind().as_keyword()
    }

    pub fn ident(self) -> Option<Ident> {
        self.kind().as_regular()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstPathPartKind {
    Keyword(Span, AstPathPartKw),
    Regular(Ident),
}

impl AstPathPartKind {
    pub fn as_keyword(self) -> Option<AstPathPartKw> {
        match self {
            AstPathPartKind::Keyword(_, kw) => Some(kw),
            _ => None,
        }
    }

    pub fn as_regular(self) -> Option<Ident> {
        match self {
            AstPathPartKind::Regular(ident) => Some(ident),
            _ => None,
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstPathPartKw {
    Crate,
    Super,
    Self_,
}

impl AstPathPartKw {
    pub fn kw(self) -> Keyword {
        match self {
            AstPathPartKw::Crate => kw!("crate"),
            AstPathPartKw::Super => kw!("super"),
            AstPathPartKw::Self_ => kw!("self"),
        }
    }
}

// === Mutability === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstMutability {
    Mut(Span),
    Ref(Span),
}

impl AstMutability {
    pub fn strip_span(self) -> Mutability {
        match self {
            AstMutability::Mut(..) => Mutability::Mut,
            AstMutability::Ref(..) => Mutability::Not,
        }
    }
}

impl HasSpan for AstMutability {
    fn span(&self) -> Span {
        let (AstMutability::Mut(span) | AstMutability::Ref(span)) = *self;
        span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstOptMutability {
    Mut(Span),
    Ref(Span),
    Implicit,
}

impl From<Option<AstMutability>> for AstOptMutability {
    fn from(value: Option<AstMutability>) -> Self {
        match value {
            Some(AstMutability::Mut(span)) => AstOptMutability::Mut(span),
            Some(AstMutability::Ref(span)) => AstOptMutability::Ref(span),
            None => AstOptMutability::Implicit,
        }
    }
}

impl AstOptMutability {
    pub fn as_explicit(self) -> Option<AstMutability> {
        match self {
            AstOptMutability::Mut(span) => Some(AstMutability::Mut(span)),
            AstOptMutability::Ref(span) => Some(AstMutability::Ref(span)),
            AstOptMutability::Implicit => None,
        }
    }

    pub fn was_explicit(self) -> bool {
        self.as_explicit().is_some()
    }

    pub fn as_muta(self) -> Mutability {
        match self {
            AstOptMutability::Mut(_) => Mutability::Mut,
            AstOptMutability::Ref(_) | AstOptMutability::Implicit => Mutability::Not,
        }
    }
}

// === Visibility === //

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct AstVisibility {
    pub span: Span,
    pub kind: AstVisibilityKind,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum AstVisibilityKind {
    Implicit,
    Priv,
    Pub,
    PubIn(AstBarePath),
}

impl AstVisibilityKind {
    pub fn is_omitted(&self) -> bool {
        matches!(self, Self::Implicit)
    }
}

// === Reference Prefix === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct AstRefPrefix {
    pub kind: AstRefPrefixKind,
    pub lifetime: Option<Lifetime>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstRefPrefixKind {
    Regular,
    Gc,
}

impl AstRefPrefixKind {
    pub fn punct(self) -> Punct {
        match self {
            AstRefPrefixKind::Regular => punct!('&'),
            AstRefPrefixKind::Gc => punct!('@'),
        }
    }

    pub fn expectation_name(self) -> Symbol {
        self.punct().expectation_name()
    }
}
