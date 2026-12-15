use crate::{
    base::{ErrorGuaranteed, Span},
    parse::ast::{AstBinOpKind, AstLit, AstUnOpKind},
    semantic::syntax::{
        AdtCtor, AdtCtorFieldIdx, DynSiteIdx, LocalNameIdent, Mutability, PatListFrontAndTail,
        ResolvedFieldIdx, SigTy, SigTyKind, SimpleTyKind,
    },
    utils::salsa::ValueIntern as _,
};
use balsa::{LateInit, Obj, ObjList, ObjPtrList, Session};
use salsa::SalsaValue;

// === Pattern === //

#[derive(Debug, Clone, SalsaValue)]
pub struct ThirLocal<'db> {
    pub mutability: Mutability,
    pub name: LocalNameIdent<'db>,
    pub ty: SigTy<'db>,
}

balsa::obj_pointee!(ThirLocal<'db> => [no_eq]);

#[derive(Debug, Clone, SalsaValue)]
pub struct ThirPat<'db> {
    pub span: Span<'db>,
    pub ty: SigTy<'db>,
    pub kind: LateInit<ThirPatKind<'db>>,
}

balsa::obj_pointee!(ThirPat<'db> => [no_eq]);

#[derive(Debug, Clone, SalsaValue)]
pub enum ThirPatKind<'db> {
    Hole,
    Binding {
        by_ref: Option<Mutability>,
        local: Obj<'db, ThirLocal<'db>>,
        and_bind: Option<Obj<'db, ThirPat<'db>>>,
    },
    Deref(Obj<'db, ThirPat<'db>>),
    Or(ObjPtrList<'db, ThirPat<'db>>),
    Slice(ThirPatListFrontAndTail<'db>),
    Tuple(ThirPatListFrontAndTail<'db>),
    Adt(Obj<'db, AdtCtor<'db>>, ObjList<'db, ThirPatField<'db>>),
    Error(ErrorGuaranteed),
}

#[derive(Debug, Clone, SalsaValue)]
pub struct ThirPatField<'db> {
    pub idx: AdtCtorFieldIdx,
    pub pat: Obj<'db, ThirPat<'db>>,
}

balsa::obj_pointee!(ThirPatField<'db> => [no_eq]);

pub type ThirPatListFrontAndTail<'db> = PatListFrontAndTail<'db, ThirPat<'db>>;

// === Body === //

#[derive(Debug, Clone, SalsaValue)]
pub struct ThirBody<'db> {
    pub arg_pats: Vec<Obj<'db, ThirPat<'db>>>,
    pub expr: Obj<'db, ThirExpr<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct ThirExpr<'db> {
    pub span: Span<'db>,
    pub ty: SigTy<'db>,
    pub kind: LateInit<ThirExprKind<'db>>,
}

balsa::obj_pointee!(ThirExpr<'db> => [no_eq]);

impl<'db> ThirExpr<'db> {
    pub fn causes_divergence(&self, s: &'db Session) -> bool {
        matches!(self.ty.r(s).kind, SigTyKind::Simple(SimpleTyKind::Never))
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub enum ThirExprKind<'db> {
    CreateZst,
    CreateLiteral(AstLit<'db>),
    CreateTuple(ObjPtrList<'db, ThirExpr<'db>>),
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
    Call(Obj<'db, ThirExpr<'db>>, ObjPtrList<'db, ThirExpr<'db>>),
    Field(Obj<'db, ThirExpr<'db>>, ResolvedFieldIdx<'db>),
    CreateBracedAdt {
        ctor: Obj<'db, AdtCtor<'db>>,
        fields: ObjList<'db, ThirStructField<'db>>,
        rest: Option<Obj<'db, ThirExpr<'db>>>,
    },
    Local(Obj<'db, ThirLocal<'db>>),
    If {
        cond: Obj<'db, ThirExpr<'db>>,
        truthy: Obj<'db, ThirExpr<'db>>,
        falsy: Option<Obj<'db, ThirExpr<'db>>>,
    },
    DynUse(DynSiteIdx, Obj<'db, ThirExpr<'db>>),
    Match(Obj<'db, ThirExpr<'db>>, ObjList<'db, ThirMatchArm<'db>>),
    Let(Obj<'db, ThirPat<'db>>, Obj<'db, ThirExpr<'db>>),
    Error(ErrorGuaranteed),
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct ThirMatchArm<'db> {
    pub span: Span<'db>,
    pub pat: Obj<'db, ThirPat<'db>>,
    pub guard: Option<Obj<'db, ThirExpr<'db>>>,
    pub body: Obj<'db, ThirExpr<'db>>,
}

balsa::obj_pointee!(ThirMatchArm<'db> => [no_eq]);

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct ThirStructField<'db> {
    pub span: Span<'db>,
    pub idx: AdtCtorFieldIdx,
    pub init: Obj<'db, ThirExpr<'db>>,
}

balsa::obj_pointee!(ThirStructField<'db> => [no_eq]);

#[derive(Debug, Clone, SalsaValue)]
pub struct ThirBlock<'db> {
    pub span: Span<'db>,
    pub stmts: Vec<ThirStmt<'db>>,
    pub last_expr: ThirBlockTrailing<'db>,
}

balsa::obj_pointee!(ThirBlock<'db> => [no_eq]);

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum ThirBlockTrailing<'db> {
    Present(Obj<'db, ThirExpr<'db>>),
    MissingCoerceNever,
    MissingNotApplicable,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum ThirStmt<'db> {
    Expr(Obj<'db, ThirExpr<'db>>),
    Let(Obj<'db, ThirLetStmt<'db>>),
}

#[derive(Debug, Clone, SalsaValue)]
pub struct ThirLetStmt<'db> {
    pub span: Span<'db>,
    pub pat: Obj<'db, ThirPat<'db>>,
    pub init: Option<Obj<'db, ThirExpr<'db>>>,
    pub else_clause: Option<Obj<'db, ThirBlock<'db>>>,
}

balsa::obj_pointee!(ThirLetStmt<'db> => [no_eq]);
