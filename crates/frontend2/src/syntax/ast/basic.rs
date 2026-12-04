use crate::{
    base::{HasSpan, Span, SpanHashable, Symbol},
    kw, punct,
    syntax::{
        ast::{AstGenericParamList, Ident, Keyword, Lifetime, Punct, TokenGroup},
        types::Mutability,
    },
};
use salsa::{Database, SalsaValue};
use std::rc::Rc;

// === Attributes === //

#[derive(Debug, Clone, SalsaValue)]
pub struct AstAttribute<'db> {
    pub span: Span<'db>,
    pub is_inner: bool,
    pub path: AstBarePath<'db>,
    pub params: TokenGroup<'db>,
}

// === Paths === //

// Bare
#[derive(Debug, Clone, SalsaValue)]
pub struct AstBarePath<'db> {
    pub span: Span<'db>,
    pub parts: Rc<[AstPathPart<'db>]>,
}

impl<'db> AstBarePath<'db> {
    pub fn as_singleton(&self) -> Option<AstPathPart<'db>> {
        self.parts
            .first()
            .copied()
            .filter(|_| self.parts.len() == 1)
    }

    pub fn as_ident(&self, db: &'db dyn Database) -> Option<Ident<'db>> {
        self.as_singleton().and_then(|v| v.ident(db))
    }

    pub fn as_symbol(&self, db: &'db dyn Database) -> Option<Symbol<'db>> {
        self.as_ident(db).map(|v| v.text)
    }
}

// Tree
#[derive(Debug, Clone, SalsaValue)]
pub struct AstTreePath<'db> {
    pub span: Span<'db>,
    pub base: Rc<[AstPathPart<'db>]>,
    pub kind: AstTreePathKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstTreePathKind<'db> {
    Direct(Option<Ident<'db>>),
    Wild(Span<'db>),
    Tree(Vec<AstTreePath<'db>>),
}

// Paramed
#[derive(Debug, Clone, SalsaValue)]
pub struct AstParamedPath<'db> {
    pub span: Span<'db>,
    pub segments: Rc<[AstParamedPathSegment<'db>]>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstParamedPathSegment<'db> {
    pub part: AstPathPart<'db>,
    pub args: Option<Box<AstGenericParamList<'db>>>,
}

// Part
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct AstPathPart<'db> {
    raw: Ident<'db>,
}

impl<'db> HasSpan<'db> for AstPathPart<'db> {
    fn span(&self, db: &'db dyn Database) -> Span<'db> {
        self.raw.span(db)
    }
}

impl<'db> AstPathPart<'db> {
    pub fn wrap_raw(raw: Ident<'db>) -> Self {
        Self { raw }
    }

    pub fn new_ident(db: &'db dyn Database, mut ident: Ident<'db>) -> Self {
        if Self::wrap_raw(ident).keyword(db).is_some() {
            ident.raw = true;
        }

        Self::wrap_raw(ident)
    }

    pub fn raw(self) -> Ident<'db> {
        self.raw
    }

    pub fn kind(self, db: &'db dyn Database) -> AstPathPartKind<'db> {
        if self.raw.matches_kw(db, kw!("crate")) {
            return AstPathPartKind::Keyword(self.span(db).to_hashable(), AstPathPartKw::Crate);
        }

        if self.raw.matches_kw(db, kw!("super")) {
            return AstPathPartKind::Keyword(self.span(db).to_hashable(), AstPathPartKw::Super);
        }

        if self.raw.matches_kw(db, kw!("self")) {
            return AstPathPartKind::Keyword(self.span(db).to_hashable(), AstPathPartKw::Self_);
        }

        AstPathPartKind::Regular(self.raw)
    }

    pub fn keyword(self, db: &'db dyn Database) -> Option<AstPathPartKw> {
        self.kind(db).as_keyword()
    }

    pub fn ident(self, db: &'db dyn Database) -> Option<Ident<'db>> {
        self.kind(db).as_regular()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AstPathPartKind<'db> {
    Keyword(SpanHashable<'db>, AstPathPartKw),
    Regular(Ident<'db>),
}

impl<'db> AstPathPartKind<'db> {
    pub fn as_keyword(self) -> Option<AstPathPartKw> {
        match self {
            AstPathPartKind::Keyword(_, kw) => Some(kw),
            _ => None,
        }
    }

    pub fn as_regular(self) -> Option<Ident<'db>> {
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

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AstMutability<'db> {
    Mut(SpanHashable<'db>),
    Ref(SpanHashable<'db>),
}

impl<'db> AstMutability<'db> {
    pub fn strip_span(self) -> Mutability {
        match self {
            AstMutability::Mut(..) => Mutability::Mut,
            AstMutability::Ref(..) => Mutability::Not,
        }
    }
}

impl<'db> HasSpan<'db> for AstMutability<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
        let (AstMutability::Mut(span) | AstMutability::Ref(span)) = *self;
        span.inner()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AstOptMutability<'db> {
    Mut(SpanHashable<'db>),
    Ref(SpanHashable<'db>),
    Implicit,
}

impl<'db> From<Option<AstMutability<'db>>> for AstOptMutability<'db> {
    fn from(value: Option<AstMutability<'db>>) -> Self {
        match value {
            Some(AstMutability::Mut(span)) => AstOptMutability::Mut(span),
            Some(AstMutability::Ref(span)) => AstOptMutability::Ref(span),
            None => AstOptMutability::Implicit,
        }
    }
}

impl<'db> AstOptMutability<'db> {
    pub fn as_explicit(self) -> Option<AstMutability<'db>> {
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

#[derive(Debug, Clone, SalsaValue)]
pub struct AstVisibility<'db> {
    pub span: Span<'db>,
    pub kind: AstVisibilityKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstVisibilityKind<'db> {
    Implicit,
    Priv,
    Pub,
    PubIn(AstBarePath<'db>),
}

impl<'db> AstVisibilityKind<'db> {
    pub fn is_omitted(&self) -> bool {
        matches!(self, Self::Implicit)
    }
}

// === Reference Prefix === //

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct AstRefPrefix<'db> {
    pub kind: AstRefPrefixKind,
    pub lifetime: Option<Lifetime<'db>>,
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

    pub fn expectation_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        self.punct().expectation_name(db)
    }
}
