use crate::{
    base::{ErrorGuaranteed, HasSpan, Span, SpanHashable},
    punct, puncts, symbol,
    syntax::ast::{
        AnyPunct, AstGenericParamList, AstItem, AstOptMutability, AstParamedPath,
        AstParamedPathSegment, AstPathPart, AstReturnTy, AstTy, Ident, Lifetime, TokenCharLit,
        TokenNumLit, TokenStrLit,
    },
};
use salsa::{Database, SalsaValue};
use std::rc::Rc;

// === Functions === //

#[derive(Debug, Clone, SalsaValue)]
pub struct AstFnDef<'db> {
    pub span: Span<'db>,
    pub name: Ident<'db>,
    pub generics: Option<AstGenericParamList<'db>>,
    pub args: Vec<AstFnArg<'db>>,
    pub ret_ty: AstReturnTy<'db>,
    pub body: Option<AstExpr<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstFnArg<'db> {
    pub span: Span<'db>,
    pub pat: Box<AstPat<'db>>,
    pub ty: Box<AstTy<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstBlock<'db> {
    pub span: Span<'db>,
    pub stmts: Vec<AstStmt<'db>>,
    pub last_expr: Option<AstExpr<'db>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstStmt<'db> {
    pub span: Span<'db>,
    pub kind: AstStmtKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstStmtKind<'db> {
    Expr(AstExpr<'db>),
    Let(AstStmtLet<'db>),
    Item(Box<AstItem<'db>>),
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstStmtLet<'db> {
    pub pat: Box<AstPat<'db>>,
    pub ascription: Option<Box<AstTy<'db>>>,
    pub init: Option<Box<AstExpr<'db>>>,
    pub else_clause: Option<Box<AstBlock<'db>>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstExpr<'db> {
    pub span: Span<'db>,
    pub kind: AstExprKind<'db>,
}

// Adapted from: https://github.com/rust-lang/rust/blob/2286e5d224b3413484cf4f398a9f078487e7b49d/compiler/rustc_ast/src/ast.rs#L1731
#[derive(Debug, Clone, SalsaValue)]
pub enum AstExprKind<'db> {
    Array(Vec<AstExpr<'db>>),
    Call(Box<AstExpr<'db>>, Vec<AstExpr<'db>>),
    GenericMethodCall {
        target: Box<AstExpr<'db>>,
        method: Ident<'db>,
        generics: Box<AstGenericParamList<'db>>,
        args: Vec<AstExpr<'db>>,
    },
    Paren(Box<AstExpr<'db>>),
    Tuple(Vec<AstExpr<'db>>),
    Binary(AstBinOpSpanned<'db>, Box<AstExpr<'db>>, Box<AstExpr<'db>>),
    Unary(AstUnOpKind, Box<AstExpr<'db>>),
    Lit(AstLit<'db>),
    Cast(Box<AstExpr<'db>>, Box<AstTy<'db>>),
    Use(Box<AstExpr<'db>>),
    Let(Box<AstPat<'db>>, Box<AstExpr<'db>>, Span<'db>),
    If {
        cond: Box<AstExpr<'db>>,
        truthy: Box<AstBlock<'db>>,
        falsy: Option<Box<AstExpr<'db>>>,
    },
    While {
        cond: Box<AstExpr<'db>>,
        block: Box<AstBlock<'db>>,
        label: Option<Lifetime<'db>>,
    },
    ForLoop {
        pat: Box<AstPat<'db>>,
        iter: Box<AstExpr<'db>>,
        body: Box<AstBlock<'db>>,
        label: Option<Lifetime<'db>>,
    },
    Loop(Box<AstBlock<'db>>, Option<Lifetime<'db>>),
    Match(Box<AstExpr<'db>>, Vec<AstMatchArm<'db>>),
    // Closure(Box<AstClosure>),
    Block(Box<AstBlock<'db>>, Option<Lifetime<'db>>),
    Assign(Box<AstExpr<'db>>, Box<AstExpr<'db>>),
    AssignOp(AstAssignOpKind, Box<AstExpr<'db>>, Box<AstExpr<'db>>),
    Field(Box<AstExpr<'db>>, Ident<'db>),
    Index(Box<AstExpr<'db>>, Box<AstExpr<'db>>),
    Range(AstRangeExpr<'db>),
    Underscore,
    Path(AstExprPath<'db>),
    AddrOf(AstOptMutability<'db>, Box<AstExpr<'db>>),
    Break(Option<Lifetime<'db>>, Option<Box<AstExpr<'db>>>),
    Continue(Option<Lifetime<'db>>),
    Return(Option<Box<AstExpr<'db>>>),
    Struct(AstExprPath<'db>, Vec<AstExprField<'db>>, AstStructRest<'db>),
    Error(ErrorGuaranteed),
}

impl<'db> AstExprKind<'db> {
    pub fn needs_semi(&self) -> bool {
        match self {
            AstExprKind::Array(..)
            | AstExprKind::Call(..)
            | AstExprKind::Paren(..)
            | AstExprKind::Tuple(..)
            | AstExprKind::Binary(..)
            | AstExprKind::Unary(..)
            | AstExprKind::Lit(..)
            | AstExprKind::Cast(..)
            | AstExprKind::Use(..)
            | AstExprKind::Let(..)
            | AstExprKind::Assign(..)
            | AstExprKind::AssignOp(..)
            | AstExprKind::Field(..)
            | AstExprKind::GenericMethodCall { .. }
            | AstExprKind::Index(..)
            | AstExprKind::Range(..)
            | AstExprKind::Underscore
            | AstExprKind::Path(..)
            | AstExprKind::AddrOf(..)
            | AstExprKind::Break(..)
            | AstExprKind::Continue(..)
            | AstExprKind::Return(..)
            | AstExprKind::Struct(..) => true,

            AstExprKind::If { .. }
            | AstExprKind::While { .. }
            | AstExprKind::ForLoop { .. }
            | AstExprKind::Loop(..)
            | AstExprKind::Match(..)
            | AstExprKind::Block(..)
            | AstExprKind::Error(..) => false,
        }
    }

    pub fn can_omit_comma_in_arm(&self) -> bool {
        matches!(self, AstExprKind::Block(_, _))
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum AstLit<'db> {
    Number(TokenNumLit<'db>),
    Char(TokenCharLit<'db>),
    String(TokenStrLit<'db>),
    Bool(AstBoolLit<'db>),
}

impl<'db> HasSpan<'db> for AstLit<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
        match self {
            AstLit::Number(v) => v.span,
            AstLit::Char(v) => v.span,
            AstLit::String(v) => v.span,
            AstLit::Bool(v) => v.span.inner(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct AstBoolLit<'db> {
    pub span: SpanHashable<'db>,
    pub value: bool,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct AstBinOpSpanned<'db> {
    pub span: Span<'db>,
    pub kind: AstBinOpKind,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstBinOpKind {
    /// The `+` operator (addition)
    Add,
    /// The `-` operator (subtraction)
    Sub,
    /// The `*` operator (multiplication)
    Mul,
    /// The `/` operator (division)
    Div,
    /// The `%` operator (modulus)
    Rem,
    /// The `&&` operator (logical and)
    And,
    /// The `||` operator (logical or)
    Or,
    /// The `^` operator (bitwise xor)
    BitXor,
    /// The `&` operator (bitwise and)
    BitAnd,
    /// The `|` operator (bitwise or)
    BitOr,
    /// The `<<` operator (shift left)
    Shl,
    /// The `>>` operator (shift right)
    Shr,
    /// The `==` operator (equality)
    Eq,
    /// The `<` operator (less than)
    Lt,
    /// The `<=` operator (less than or equal to)
    Le,
    /// The `!=` operator (not equal to)
    Ne,
    /// The `>=` operator (greater than or equal to)
    Ge,
    /// The `>` operator (greater than)
    Gt,
}

impl AstBinOpKind {
    pub fn punct(self) -> AnyPunct {
        match self {
            AstBinOpKind::Add => punct!('+').into(),
            AstBinOpKind::Sub => punct!('-').into(),
            AstBinOpKind::Mul => punct!('*').into(),
            AstBinOpKind::Div => punct!('/').into(),
            AstBinOpKind::Rem => punct!('%').into(),
            AstBinOpKind::And => puncts!("&&").into(),
            AstBinOpKind::Or => puncts!("||").into(),
            AstBinOpKind::BitXor => punct!('^').into(),
            AstBinOpKind::BitAnd => punct!('&').into(),
            AstBinOpKind::BitOr => punct!('|').into(),
            AstBinOpKind::Shl => puncts!("<<").into(),
            AstBinOpKind::Shr => puncts!(">>").into(),
            AstBinOpKind::Eq => puncts!("==").into(),
            AstBinOpKind::Lt => punct!('<').into(),
            AstBinOpKind::Le => puncts!("<=").into(),
            AstBinOpKind::Ne => puncts!("!=").into(),
            AstBinOpKind::Ge => punct!('>').into(),
            AstBinOpKind::Gt => puncts!(">=").into(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstAssignOpKind {
    /// The `+=` operator (addition)
    Add,
    /// The `-=` operator (subtraction)
    Sub,
    /// The `*=` operator (multiplication)
    Mul,
    /// The `/=` operator (division)
    Div,
    /// The `%=` operator (modulus)
    Rem,
    /// The `^=` operator (bitwise xor)
    BitXor,
    /// The `&=` operator (bitwise and)
    BitAnd,
    /// The `|=` operator (bitwise or)
    BitOr,
    /// The `<<=` operator (shift left)
    Shl,
    /// The `>>=` operator (shift right)
    Shr,
}

impl AstAssignOpKind {
    pub fn punct(self) -> AnyPunct {
        match self {
            AstAssignOpKind::Add => puncts!("+=").into(),
            AstAssignOpKind::Sub => puncts!("-=").into(),
            AstAssignOpKind::Mul => puncts!("*=").into(),
            AstAssignOpKind::Div => puncts!("/=").into(),
            AstAssignOpKind::Rem => puncts!("%=").into(),
            AstAssignOpKind::BitXor => puncts!("^=").into(),
            AstAssignOpKind::BitAnd => puncts!("&=").into(),
            AstAssignOpKind::BitOr => puncts!("|=").into(),
            AstAssignOpKind::Shl => puncts!("<<=").into(),
            AstAssignOpKind::Shr => puncts!(">>=").into(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstUnOpKind {
    /// The `*` operator for dereferencing
    Deref,
    /// The `!` operator for logical inversion
    Not,
    /// The `-` operator for negation
    Neg,
}

impl AstUnOpKind {
    pub fn punct(self) -> AnyPunct {
        match self {
            AstUnOpKind::Deref => punct!('*').into(),
            AstUnOpKind::Not => punct!('!').into(),
            AstUnOpKind::Neg => punct!('-').into(),
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstRangeExpr<'db> {
    pub low: Option<Box<AstExpr<'db>>>,
    pub high: Option<Box<AstExpr<'db>>>,
    pub limits: AstRangeLimits,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AstRangeLimits {
    /// Inclusive at the beginning, exclusive at the end.
    HalfOpen,
    /// Inclusive at the beginning and end.
    Closed,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstExprField<'db> {
    pub name: Ident<'db>,
    pub expr: Option<Box<AstExpr<'db>>>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstStructRest<'db> {
    /// `..x`.
    Base(Box<AstExpr<'db>>),
    /// `..`.
    Rest(Span<'db>),
    /// No trailing `..` or expression.
    None,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstExprPath<'db> {
    pub span: Span<'db>,
    pub kind: AstExprPathKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstExprPathKind<'db> {
    /// A bare path with some generic parameterizations.
    Bare(AstParamedPath<'db>),

    /// A path starting with `Self` with an optional rest.
    SelfTy(Span<'db>, Option<AstParamedPath<'db>>),

    /// A path starting with an explicit qualifier with an mandatory rest path.
    Qualified(Box<AstQualification<'db>>, AstParamedPath<'db>),

    /// An invalid path.
    Error(ErrorGuaranteed),
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstQualification<'db> {
    pub span: Span<'db>,
    pub self_ty: AstTy<'db>,
    pub as_trait: Option<AstTy<'db>>,
}

// === Patterns === //

#[derive(Debug, Clone, SalsaValue)]
pub struct AstPat<'db> {
    pub span: Span<'db>,
    pub kind: AstPatKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstPatKind<'db> {
    Hole,
    Path {
        binding_mode: AstBindingMode<'db>,
        path: AstExprPath<'db>,
        and_bind: Option<Box<AstPat<'db>>>,
    },
    PathAndBrace(
        AstExprPath<'db>,
        Vec<AstPatField<'db>>,
        AstPatStructRest<'db>,
    ),
    PathAndParen(AstExprPath<'db>, Vec<AstPat<'db>>),
    Or(Vec<AstPat<'db>>),
    Tuple(Vec<AstPat<'db>>),
    Ref(AstOptMutability<'db>, Box<AstPat<'db>>),
    Slice(Vec<AstPat<'db>>),
    Rest,
    Paren(Box<AstPat<'db>>),
    Range(AstRangeExpr<'db>),
    Lit(Box<AstExpr<'db>>),
    Error(ErrorGuaranteed),
}

impl<'db> AstPatKind<'db> {
    pub fn self_token(db: &'db dyn Database, span: Span<'db>, muta: AstOptMutability<'db>) -> Self {
        AstPatKind::Path {
            binding_mode: AstBindingMode {
                by_ref: AstOptMutability::Implicit,
                local_muta: muta,
            },
            path: AstExprPath {
                span,
                kind: AstExprPathKind::Bare(AstParamedPath {
                    span,
                    segments: Rc::from_iter([AstParamedPathSegment {
                        part: AstPathPart::wrap_raw(Ident {
                            span: span.to_hashable(),
                            text: symbol!(db, "self"),
                            raw: false,
                        }),
                        args: None,
                    }]),
                }),
            },
            and_bind: None,
        }
    }

    pub fn is_self_token(&self, db: &'db dyn Database) -> bool {
        if let AstPatKind::Path {
            binding_mode:
                AstBindingMode {
                    by_ref: AstOptMutability::Implicit,
                    local_muta: _,
                },
            path:
                AstExprPath {
                    span: _,
                    kind: AstExprPathKind::Bare(AstParamedPath { span: _, segments }),
                },
            and_bind: None,
        } = self
            && let [AstParamedPathSegment { part, args: None }] = &**segments
            && part.keyword(db) == Some(super::AstPathPartKw::Self_)
        {
            true
        } else {
            false
        }
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct AstBindingMode<'db> {
    pub by_ref: AstOptMutability<'db>,
    pub local_muta: AstOptMutability<'db>,
}

impl<'db> AstBindingMode<'db> {
    pub fn was_specified(self) -> bool {
        self.by_ref.was_explicit() || self.local_muta.was_explicit()
    }
}

impl<'db> HasSpan<'db> for AstBindingMode<'db> {
    fn span(&self, db: &'db dyn Database) -> Span<'db> {
        match (self.by_ref.as_explicit(), self.local_muta.as_explicit()) {
            (Some(v), None) | (None, Some(v)) => v.span(db),
            (Some(lhs), Some(rhs)) => lhs.span(db).to(db, rhs.span(db)),
            (None, None) => Span::DUMMY,
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstPatField<'db> {
    pub span: Span<'db>,
    pub name: Ident<'db>,
    pub kind: AstPatFieldKind<'db>,
}

#[derive(Debug, Clone, SalsaValue)]
pub enum AstPatFieldKind<'db> {
    Bare(AstOptMutability<'db>),
    WithPat(Box<AstPat<'db>>),
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum AstPatStructRest<'db> {
    Rest(Span<'db>),
    None,
}

#[derive(Debug, Clone, SalsaValue)]
pub struct AstMatchArm<'db> {
    pub span: Span<'db>,
    pub pat: Box<AstPat<'db>>,
    pub guard: Option<Box<AstExpr<'db>>>,
    pub body: Box<AstExpr<'db>>,
}
