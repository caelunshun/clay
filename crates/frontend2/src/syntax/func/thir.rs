use crate::{
    base::{ErrorGuaranteed, Span},
    syntax::{
        ast::AstLit,
        func::{LocalNameIdent, PatListFrontAndTail, ResolvedFieldIdx},
        types::{AdtCtor, AdtCtorFieldIdx, DynSiteIdx, Mutability, SigTy, SigTyKind, SimpleTyKind},
    },
};
use balsa::{LateInit, Obj, Session};

// === Pattern === //

#[derive(Debug, Clone)]
pub struct ThirLocal<'db> {
    pub mutability: Mutability,
    pub name: LocalNameIdent<'db>,
    pub ty: SigTy<'db>,
}

#[derive(Debug, Clone)]
pub struct ThirPat<'db> {
    pub span: Span<'db>,
    pub ty: SigTy<'db>,
    pub kind: LateInit<ThirPatKind<'db>>,
}

#[derive(Debug, Clone)]
pub enum ThirPatKind<'db> {
    Hole,
    Binding {
        by_ref: Option<Mutability>,
        local: Obj<'db, ThirLocal<'db>>,
        and_bind: Option<Obj<'db, ThirPat<'db>>>,
    },
    Deref(Obj<'db, ThirPat<'db>>),
    Or(Obj<'db, [Obj<'db, ThirPat<'db>>]>),
    Slice(ThirPatListFrontAndTail<'db>),
    Tuple(ThirPatListFrontAndTail<'db>),
    Adt(Obj<'db, AdtCtor<'db>>, Obj<'db, [ThirPatField<'db>]>),
    Error(ErrorGuaranteed),
}

#[derive(Debug, Clone)]
pub struct ThirPatField<'db> {
    pub idx: AdtCtorFieldIdx,
    pub pat: Obj<'db, ThirPat<'db>>,
}

pub type ThirPatListFrontAndTail<'db> = PatListFrontAndTail<'db, ThirPat<'db>>;

// === Body === //

#[derive(Debug, Clone)]
pub struct ThirBody<'db> {
    pub arg_pats: Vec<Obj<'db, ThirPat<'db>>>,
    pub expr: Obj<'db, ThirExpr<'db>>,
}

#[derive(Debug, Clone)]
pub struct ThirExpr<'db> {
    pub span: Span<'db>,
    pub ty: SigTy<'db>,
    pub kind: LateInit<ThirExprKind<'db>>,
}

impl<'db> ThirExpr<'db> {
    pub fn causes_divergence(&self, db: &'db Session) -> bool {
        matches!(self.ty.r(db).kind, SigTyKind::Simple(SimpleTyKind::Never))
    }
}

#[derive(Debug, Clone)]
pub enum ThirExprKind<'db> {
    CreateZst,
    CreateLiteral(AstLit<'db>),
    CreateTuple(Obj<'db, [Obj<'db, ThirExpr<'db>>]>),
    PrimitiveBinOp(
        AstBinOpKind,
        Obj<'db, ThirExpr<'db>>,
        Obj<'db, ThirExpr<'db>>,
    ),
    PrimitiveUnOp(AstUnOpKind, Obj<'db, ThirExpr<'db>>),
    NoOp(Obj<'db, ThirExpr<'db>>),
    Break(Obj<'db, ThirExpr<'db>>, Obj<'db, ThirExpr<'db>>),
    Continue(Obj<'db, ThirExpr<'db>>),
    Return(Obj<'db, ThirExpr<'db>>),
    Assign(Obj<'db, ThirExpr<'db>>, Obj<'db, ThirExpr<'db>>),
    Block(Obj<'db, ThirBlock<'db>>),
    Loop(Obj<'db, ThirBlock<'db>>),
    AddrOf(Mutability, Obj<'db, ThirExpr<'db>>),
    Call(Obj<'db, ThirExpr<'db>>, Obj<'db, [Obj<'db, ThirExpr<'db>>]>),
    Field(Obj<'db, ThirExpr<'db>>, ResolvedFieldIdx<'db>),
    CreateBracedAdt {
        ctor: Obj<'db, AdtCtor<'db>>,
        fields: Obj<'db, [ThirStructField<'db>]>,
        rest: Option<Obj<'db, ThirExpr<'db>>>,
    },
    Local(Obj<'db, ThirLocal<'db>>),
    If {
        cond: Obj<'db, ThirExpr<'db>>,
        truthy: Obj<'db, ThirExpr<'db>>,
        falsy: Option<Obj<'db, ThirExpr<'db>>>,
    },
    DynUse(DynSiteIdx, Obj<'db, ThirExpr<'db>>),
    Match(Obj<'db, ThirExpr<'db>>, Obj<'db, [ThirMatchArm<'db>]>),
    Let(Obj<'db, ThirPat<'db>>, Obj<'db, ThirExpr<'db>>),
    Error(ErrorGuaranteed),
}

#[derive(Debug, Copy, Clone)]
pub struct ThirMatchArm<'db> {
    pub span: Span<'db>,
    pub pat: Obj<'db, ThirPat<'db>>,
    pub guard: Option<Obj<'db, ThirExpr<'db>>>,
    pub body: Obj<'db, ThirExpr<'db>>,
}

#[derive(Debug, Copy, Clone)]
pub struct ThirStructField<'db> {
    pub span: Span<'db>,
    pub idx: AdtCtorFieldIdx,
    pub init: Obj<'db, ThirExpr<'db>>,
}

#[derive(Debug, Clone)]
pub struct ThirBlock<'db> {
    pub span: Span<'db>,
    pub stmts: Vec<ThirStmt<'db>>,
    pub last_expr: ThirBlockTrailing<'db>,
}

#[derive(Debug, Copy, Clone)]
pub enum ThirBlockTrailing<'db> {
    Present(Obj<'db, ThirExpr<'db>>),
    MissingCoerceNever,
    MissingNotApplicable,
}

#[derive(Debug, Copy, Clone)]
pub enum ThirStmt<'db> {
    Expr(Obj<'db, ThirExpr<'db>>),
    Let(Obj<'db, ThirLetStmt<'db>>),
}

#[derive(Debug, Clone)]
pub struct ThirLetStmt<'db> {
    pub span: Span<'db>,
    pub pat: Obj<'db, ThirPat<'db>>,
    pub init: Option<Obj<'db, ThirExpr<'db>>>,
    pub else_clause: Option<Obj<'db, ThirBlock<'db>>>,
}
