use crate::{
    base::{ErrorGuaranteed, HasSpan, Span, SpanHashable, Symbol},
    symbol,
    syntax::{
        ast::{
            AstAssignOpKind, AstBinOpSpanned, AstLit, AstOptMutability, AstPatStructRest,
            AstRangeLimits, AstUnOpKind, Ident,
        },
        def::EnumVariantItem,
        func::{FnItem, PatListFrontAndTail},
        types::{Mutability, SigGenericList, SigTraitSpec, SigTy},
    },
};
use balsa::{LateInit, Obj, ObjList, ObjPtrList, Session, obj_pointee};
use std::fmt;

// === Pattern === //

#[derive(Debug, Clone)]
pub struct HirLocal<'db> {
    pub mutability: Mutability,
    pub name: LocalNameIdent<'db>,
}

obj_pointee!(HirLocal<'db>);

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum LocalNameIdent<'db> {
    User(Ident<'db>),
    SelfName(SpanHashable<'db>),
}

impl<'db> fmt::Display for LocalNameIdent<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_symbol().fmt(f)
    }
}

impl<'db> LocalNameIdent<'db> {
    pub fn with_span(self, span: Span<'db>) -> Self {
        match self {
            LocalNameIdent::User(ident) => LocalNameIdent::User(ident.with_span(span)),
            LocalNameIdent::SelfName(_span) => LocalNameIdent::SelfName(span.to_hashable()),
        }
    }

    pub fn as_symbol(self) -> LocalNameSymbol<'db> {
        match self {
            LocalNameIdent::User(ident) => LocalNameSymbol::User(ident.text),
            LocalNameIdent::SelfName(_span) => LocalNameSymbol::SelfName,
        }
    }
}

impl<'db> HasSpan<'db> for LocalNameIdent<'db> {
    fn span(&self, db: &'db Session) -> Span<'db> {
        match *self {
            LocalNameIdent::User(ident) => ident.span(db),
            LocalNameIdent::SelfName(span) => span.inner(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum LocalNameSymbol<'db> {
    User(Symbol<'db>),
    SelfName,
}

impl<'db> fmt::Display for LocalNameSymbol<'db> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LocalNameSymbol::User(symbol) => symbol.fmt(f),
            LocalNameSymbol::SelfName => f.write_str("self"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct HirPat<'db> {
    pub span: Span<'db>,
    pub kind: HirPatKind<'db>,
}

obj_pointee!(HirPat<'db>);

#[derive(Debug, Clone)]
pub enum HirPatKind<'db> {
    /// Ignore the destructure target.
    Hole,

    /// Define a new local. Only available in defining patterns.
    Binding(
        AstOptMutability<'db>,
        Obj<'db, HirLocal<'db>>,
        Option<Obj<'db, HirPat<'db>>>,
    ),

    /// Match an array or slice of patterns.
    Slice(HirPatListFrontAndTail<'db>),

    /// Match a tuple of patterns.
    Tuple(HirPatListFrontAndTail<'db>),

    /// Match a literal.
    Lit(Obj<'db, HirExpr<'db>>),

    /// Match a variety of options.
    Or(ObjPtrList<'db, HirPat<'db>>),

    /// Match the dereference of something.
    Deref(Mutability, Obj<'db, HirPat<'db>>),

    /// Match a unit struct or enum variant.
    AdtUnit(AdtCtorUnresolved<'db>),

    /// Match a tuple struct or enum variant.
    AdtTuple(AdtCtorUnresolved<'db>, HirPatListFrontAndTail<'db>),

    /// Match a named struct or enum variant.
    AdtNamed(
        AdtCtorUnresolved<'db>,
        ObjList<'db, HirPatNamedField<'db>>,
        AstPatStructRest<'db>,
    ),

    /// Bind to a target place expression. Only available in destructuring patterns.
    PlaceExpr(Obj<'db, HirExpr<'db>>),

    /// Matches a range of scalar values.
    Range(HirRangeExpr<'db>),

    /// Failed to lower the pattern.
    Error(ErrorGuaranteed),
}

#[derive(Debug, Copy, Clone)]
pub enum AdtCtorUnresolved<'db> {
    ResolvedTy(SigTy<'db>),
    ResolvedEnumVariant(Obj<'db, EnumVariantItem<'db>>, SigGenericList<'db>),
    UnresolvedEnumVariant(SigTy<'db>, Ident<'db>),
}

#[derive(Debug, Copy, Clone)]
pub struct HirPatNamedField<'db> {
    pub name: Ident<'db>,
    pub pat: Obj<'db, HirPat<'db>>,
}

obj_pointee!(HirPatNamedField<'db>);

pub type HirPatListFrontAndTail<'db> = PatListFrontAndTail<'db, HirPat<'db>>;

// === Body === //

#[derive(Debug, Clone)]
pub struct HirBlock<'db> {
    pub span: Span<'db>,
    pub stmts: Vec<HirStmt<'db>>,
    pub last_expr: Option<Obj<'db, HirExpr<'db>>>,
}

obj_pointee!(HirBlock<'db>);

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum HirStmt<'db> {
    Expr(Obj<'db, HirExpr<'db>>),
    Let(Obj<'db, HirLetStmt<'db>>),
}

#[derive(Debug, Clone)]
pub struct HirLetStmt<'db> {
    pub span: Span<'db>,
    pub pat: Obj<'db, HirPat<'db>>,
    pub ascription: Option<SigTy<'db>>,
    pub init: Option<Obj<'db, HirExpr<'db>>>,
    pub else_clause: Option<Obj<'db, HirBlock<'db>>>,
}

obj_pointee!(HirLetStmt<'db>);

#[derive(Debug, Clone)]
pub struct HirExpr<'db> {
    pub span: Span<'db>,
    pub kind: LateInit<HirExprKind<'db>>,
}

obj_pointee!(HirExpr<'db>);

#[derive(Debug, Clone)]
pub enum HirExprKind<'db> {
    Array(ObjPtrList<'db, HirExpr<'db>>),
    Call(Obj<'db, HirExpr<'db>>, ObjPtrList<'db, HirExpr<'db>>),
    Tuple(ObjPtrList<'db, HirExpr<'db>>),
    Binary(
        AstBinOpSpanned<'db>,
        Obj<'db, HirExpr<'db>>,
        Obj<'db, HirExpr<'db>>,
    ),
    Unary(AstUnOpKind, Obj<'db, HirExpr<'db>>),
    Literal(AstLit<'db>),
    AdtCtorTy(SigTy<'db>),
    AdtCtorEnumVariant(Obj<'db, EnumVariantItem<'db>>, SigGenericList<'db>),
    FnItemLit(Obj<'db, FnItem<'db>>, Option<SigGenericList<'db>>),
    TypeRelative {
        self_ty: SigTy<'db>,
        as_trait: Option<SigTraitSpec<'db>>,
        assoc_name: Ident<'db>,
        assoc_args: Option<SigGenericList<'db>>,
    },
    Cast(Obj<'db, HirExpr<'db>>, SigTy<'db>),
    Use(Obj<'db, HirExpr<'db>>),
    If {
        cond: Obj<'db, HirExpr<'db>>,
        truthy: Obj<'db, HirExpr<'db>>,
        falsy: Option<Obj<'db, HirExpr<'db>>>,
    },
    While(Obj<'db, HirExpr<'db>>, Obj<'db, HirBlock<'db>>),
    Let(Obj<'db, HirPat<'db>>, Obj<'db, HirExpr<'db>>),
    ForLoop {
        pat: Obj<'db, HirPat<'db>>,
        iter: Obj<'db, HirExpr<'db>>,
        body: Obj<'db, HirBlock<'db>>,
    },
    Loop(Obj<'db, HirBlock<'db>>),
    Match(Obj<'db, HirExpr<'db>>, ObjPtrList<'db, HirMatchArm<'db>>),
    Block(Obj<'db, HirBlock<'db>>),
    Assign(Obj<'db, HirPat<'db>>, Obj<'db, HirExpr<'db>>),
    AssignOp(
        AstAssignOpKind,
        Obj<'db, HirExpr<'db>>,
        Obj<'db, HirExpr<'db>>,
    ),
    Field(Obj<'db, HirExpr<'db>>, Ident<'db>),
    MethodCall {
        receiver: Obj<'db, HirExpr<'db>>,
        name: Ident<'db>,
        generics: Option<SigGenericList<'db>>,
        args: ObjPtrList<'db, HirExpr<'db>>,
    },
    Index(Obj<'db, HirExpr<'db>>, Obj<'db, HirExpr<'db>>),
    Range(HirRangeExpr<'db>),
    Local(Obj<'db, HirLocal<'db>>),
    AddrOf(Mutability, Obj<'db, HirExpr<'db>>),
    Break {
        label: HirLabelledBlock<'db>,
        value: Option<Obj<'db, HirExpr<'db>>>,
    },
    Continue(HirLabelledBlock<'db>),
    Return(Obj<'db, HirExpr<'db>>),
    Struct(HirStructExpr<'db>),
    Error(ErrorGuaranteed),
}

#[derive(Debug, Copy, Clone)]
pub struct HirRangeExpr<'db> {
    pub low: Option<Obj<'db, HirExpr<'db>>>,
    pub high: Option<Obj<'db, HirExpr<'db>>>,
    pub limits: AstRangeLimits,
}

#[derive(Debug, Copy, Clone)]
pub struct HirStructExpr<'db> {
    pub ctor_span: Span<'db>,
    pub ctor: AdtCtorUnresolved<'db>,
    pub fields: ObjList<'db, HirStructNamedField<'db>>,
    pub rest: Option<Obj<'db, HirExpr<'db>>>,
}

#[derive(Debug, Copy, Clone)]
pub struct HirStructNamedField<'db> {
    pub name: Ident<'db>,
    pub init: Obj<'db, HirExpr<'db>>,
}

obj_pointee!(HirStructNamedField<'db>);

#[derive(Debug, Clone)]
pub struct HirMatchArm<'db> {
    pub span: Span<'db>,
    pub pat: Obj<'db, HirPat<'db>>,
    pub guard: Option<Obj<'db, HirExpr<'db>>>,
    pub body: Obj<'db, HirExpr<'db>>,
}

obj_pointee!(HirMatchArm<'db>);

// === Labels === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct HirLabelledBlock<'db> {
    pub target: Obj<'db, HirExpr<'db>>,
    pub kind: LabelTargetKind,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum LabelTargetKind {
    Loop,
    While,
    For,
    Block,
}

impl LabelTargetKind {
    pub fn implicit_innermost(self) -> bool {
        match self {
            LabelTargetKind::Loop | LabelTargetKind::While | LabelTargetKind::For => true,
            LabelTargetKind::Block => false,
        }
    }

    pub fn can_break_with_value(self) -> bool {
        match self {
            LabelTargetKind::Loop | LabelTargetKind::Block => true,
            LabelTargetKind::While | LabelTargetKind::For => false,
        }
    }

    pub fn can_continue(self) -> bool {
        match self {
            LabelTargetKind::Loop | LabelTargetKind::While | LabelTargetKind::For => true,
            LabelTargetKind::Block => false,
        }
    }

    pub fn what<'db>(self, db: &'db Session) -> Symbol<'db> {
        match self {
            LabelTargetKind::Loop => symbol!(db, "`loop`"),
            LabelTargetKind::While => symbol!(db, "`while` loop"),
            LabelTargetKind::For => symbol!(db, "`for` loop"),
            LabelTargetKind::Block => symbol!(db, "named block"),
        }
    }

    pub fn a_what<'db>(self, db: &'db Session) -> Symbol<'db> {
        match self {
            LabelTargetKind::Loop => symbol!(db, "a `loop`"),
            LabelTargetKind::While => symbol!(db, "a `while` loop"),
            LabelTargetKind::For => symbol!(db, "a `for` loop"),
            LabelTargetKind::Block => symbol!(db, "a named block"),
        }
    }
}
