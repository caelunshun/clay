use crate::{
    base::Span,
    syntax::{
        ast::Ident,
        defs::{FnId, ImplId, TraitId},
        func::HirPat,
        types::SigTy,
    },
};
use balsa::{Obj, Session};

impl FnId {
    pub fn name(self, s: &Session) -> Ident {
        todo!()
    }

    pub fn owner(self, s: &Session) -> FnOwner {
        todo!()
    }

    pub fn fn_sig(self, s: &Session) -> &FnSig {
        todo!()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum FnOwner {
    Item,
    TraitMember { owner: TraitId, idx: u32 },
    InherentImplMember { owner: ImplId, idx: u32 },
}

#[derive(Debug, Clone)]
pub struct FnSig {
    pub inputs: Vec<FnArg>,
    pub output: SigTy,
}

#[derive(Debug, Copy, Clone)]
pub struct FnArg {
    pub span: Span,
    pub pat: Obj<HirPat>,
    pub ty: SigTy,
}
