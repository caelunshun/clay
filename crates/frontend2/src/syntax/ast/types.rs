use crate::{
    base::{ErrorGuaranteed, HasSpan, Span},
    syntax::ast::{AstBarePath, AstOptMutability, Ident, Lifetime},
};
use salsa::{Database, SalsaValue};

// === Clauses === //

/// A path with some generic parameters (e.g. `MyStruct<'a, B, C>`, `MyTrait<'a, B, C = D, E: F>`).
#[derive(Debug, Clone, SalsaValue)]
pub struct AstNamedSpec<'db> {
    pub span: Span<'db>,
    pub path: AstBarePath<'db>,
    pub params: Option<AstGenericParamList<'db>>,
}

/// A list of trait clauses (e.g. `'a + MyImplClause + for<'b> MyOtherClause<'b>`).
#[derive(Debug, Clone, SalsaValue)]
pub struct AstTraitClauseList<'db> {
    pub span: Span<'db>,
    pub clauses: Vec<Result<AstTraitClause<'db>, ErrorGuaranteed>>,
}

/// A singular trait clause (e.g. `'a`, `MyImplClause`, `for<'b> MyOtherClause<'b>`).
#[derive(Debug, Clone, SalsaValue)]
pub enum AstTraitClause<'db> {
    Outlives(AstTraitOutlivesClause<'db>),
    Trait(AstTraitImplClause<'db>),
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstTraitOutlivesClause<'db> {
    pub span: Span<'db>,
    pub kind: OutlivesKind,
    pub other: AstTyOrRe<'db>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum OutlivesKind {
    Shorter,
    Longer,
}

/// A trait clause with an optional HRTB binder.
#[derive(Debug, Clone, SalsaValue)]
pub struct AstTraitImplClause<'db> {
    pub span: Span<'db>,
    pub binder: Option<AstHrtbBinder<'db>>,
    pub spec: AstNamedSpec<'db>,
}

/// An HRTB binder (e.g. `for<'a, 'b: 'a, T: Spec>`).
#[derive(Debug, Clone, SalsaValue)]
pub struct AstHrtbBinder<'db> {
    pub span: Span<'db>,
    pub params: AstGenericParamList<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstGenericParamList<'db> {
    pub span: Span<'db>,
    pub list: Vec<AstGenericParam<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstGenericParam<'db> {
    pub span: Span<'db>,
    pub kind: AstGenericParamKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstGenericParamKind<'db> {
    /// A bare type (e.g. `u32`, `(u32, &'a i32)?`).
    PositionalTy(AstTy<'db>),

    /// A bare region (e.g. `'a`, `'_`)
    PositionalRe(Lifetime<'db>),

    /// A name with a clause list (e.g. `MyAssoc: Foo + Bar`, `T: 'gc`).
    InheritTy(Ident<'db>, AstTraitClauseList<'db>),

    /// A region with a clause list (e.g. `'a: 'b + 'c`).
    InheritRe(Lifetime<'db>, AstTraitClauseList<'db>),

    /// A name with an equality to a type (e.g. `MyAssoc = u32`).
    TyEquals(Ident<'db>, AstTy<'db>),
}

#[derive(Debug, Copy, Clone)]
pub enum AstGenericDef<'db, 'a> {
    Ty(Ident<'db>, Option<&'a AstTraitClauseList<'db>>),
    Re(Lifetime<'db>, Option<&'a AstTraitClauseList<'db>>),
}

#[derive(Debug, Copy, Clone)]
pub enum AstGenericPositional<'db, 'a> {
    Ty(&'a AstTy<'db>),
    Re(&'a Lifetime<'db>),
}

impl<'db> AstGenericParamKind<'db> {
    pub fn as_generic_def(&self, db: &'db dyn Database) -> Option<AstGenericDef<'db, '_>> {
        match self {
            AstGenericParamKind::PositionalTy(ty) => {
                ty.as_ident(db).map(|ident| AstGenericDef::Ty(ident, None))
            }
            AstGenericParamKind::PositionalRe(re) => Some(AstGenericDef::Re(*re, None)),
            AstGenericParamKind::InheritTy(ident, clauses) => {
                Some(AstGenericDef::Ty(*ident, Some(clauses)))
            }
            AstGenericParamKind::InheritRe(re, clauses) => {
                Some(AstGenericDef::Re(*re, Some(clauses)))
            }
            AstGenericParamKind::TyEquals(..) => None,
        }
    }

    pub fn as_positional(&self) -> Option<AstGenericPositional<'db, '_>> {
        match self {
            AstGenericParamKind::PositionalTy(ty) => Some(AstGenericPositional::Ty(ty)),
            AstGenericParamKind::PositionalRe(re) => Some(AstGenericPositional::Re(re)),
            AstGenericParamKind::InheritTy(..)
            | AstGenericParamKind::InheritRe(..)
            | AstGenericParamKind::TyEquals(..) => None,
        }
    }
}

// === Types === //

#[derive(Debug, Clone, SalsaValue)]
pub enum AstTyOrRe<'db> {
    Re(Lifetime<'db>),
    Ty(AstTy<'db>),
}

impl<'db> HasSpan<'db> for AstTyOrRe<'db> {
    fn span(&self, db: &'db dyn Database) -> Span<'db> {
        match self {
            AstTyOrRe::Re(v) => v.span(db),
            AstTyOrRe::Ty(v) => v.span,
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstTy<'db> {
    pub span: Span<'db>,
    pub kind: AstTyKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstTyKind<'db> {
    This,
    Name(AstBarePath<'db>, Option<AstGenericParamList<'db>>),
    Reference(
        Option<Lifetime<'db>>,
        AstOptMutability<'db>,
        Box<AstTy<'db>>,
    ),
    Trait(
        Option<Lifetime<'db>>,
        AstOptMutability<'db>,
        AstTraitClauseList<'db>,
    ),
    Paren(Box<AstTy<'db>>),
    Tuple(Vec<AstTy<'db>>),
    Project(Box<AstTy<'db>>, Box<AstNamedSpec<'db>>, Ident<'db>),
    Infer,
    Error(ErrorGuaranteed),
}

impl<'db> AstTy<'db> {
    pub fn as_ident(&self, db: &'db dyn Database) -> Option<Ident<'db>> {
        match &self.kind {
            AstTyKind::Name(path, list) if list.is_none() => path.as_ident(db),
            _ => None,
        }
    }

    pub fn is_omitted(&self) -> bool {
        matches!(self.kind, AstTyKind::Error(_))
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstReturnTy<'db> {
    Omitted,
    Present(AstTy<'db>),
}
