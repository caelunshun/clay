use crate::{
    base::Span,
    syntax::{
        ast::Ident,
        defs::{FnId, FnIdMethodIdx, ImplId, TraitId},
        func::HirPat,
        types::SigTy,
    },
};
use balsa::{Obj, Session};

impl FnId {
    pub fn name(self, s: &Session) -> Ident {
        todo!()
    }

    pub fn owner(self, s: &Session) -> FnIdOwner {
        todo!()
    }

    pub fn fn_sig(self, s: &Session) -> &FnIdSig {
        todo!()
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
