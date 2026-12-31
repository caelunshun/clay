use crate::{
    base::Span,
    syntax::{
        ast::Ident,
        defs::{FnId, FnIdMethodIdx, ImplId, TraitId},
        func::{HirExpr, HirPat, MirBody, ThirBody},
        types::SigTy,
    },
};
use balsa::{Obj, Session, split_query};
use salsa::Database;

split_query! {
    pub tracked[no_eq, returns(copy)] fn fn_hir(db: &dyn Database, id: FnId) -> Option<Obj<HirExpr>>;

    pub tracked[no_eq, returns(as_ref)] fn fn_thir(db: &dyn Database, id: FnId) -> Option<ThirBody>;

    pub tracked[no_eq, returns(as_ref)] fn fn_mir(db: &dyn Database, id: FnId) -> Option<MirBody>;

    pub tracked fn fn_borrowck(db: &dyn Database, id: FnId);
}

impl FnId {
    pub fn name(self, s: &Session) -> Ident {
        todo!()
    }

    pub fn owner(self, s: &Session) -> FnIdOwner {
        todo!()
    }

    pub fn sig(self, s: &Session) -> &FnIdSig {
        todo!()
    }

    pub fn hir(self, s: &Session) -> Option<Obj<HirExpr>> {
        fn_hir(s.db(), self)
    }

    pub fn thir(self, s: &Session) -> Option<&ThirBody> {
        fn_thir(s.db(), self)
    }

    pub fn mir(self, s: &Session) -> Option<&MirBody> {
        fn_mir(s.db(), self)
    }

    pub fn borrowck(self, s: &Session) {
        fn_borrowck(s.db(), self);
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum FnIdOwner {
    Item,
    TraitDefMember {
        trait_: TraitId,
        index: FnIdMethodIdx,
    },
    TraitImplMember {
        impl_: ImplId,
        trait_: TraitId,
        index: FnIdMethodIdx,
    },
    InherentImplMember {
        impl_: ImplId,
        index: FnIdMethodIdx,
    },
}

impl FnIdOwner {
    pub fn expect_inherent_impl(self) -> ImplId {
        match self {
            FnIdOwner::InherentImplMember { impl_, index: _ } => impl_,
            _ => panic!("expected inherent impl"),
        }
    }
}

#[derive(Debug, Clone)]
pub struct FnIdSig {
    pub has_self_param: bool,
    pub inputs: Vec<FnArg>,
    pub output: SigTy,
}

#[derive(Debug, Copy, Clone)]
pub struct FnArg {
    pub span: Span,
    pub pat: Obj<HirPat>,
    pub ty: SigTy,
}
