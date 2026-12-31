use crate::{
    base::Symbol,
    syntax::{
        defs::{FnId, ImplId, TraitId},
        types::{SigTraitClauseList, SigTraitInstance, SigTy, TypeGeneric},
    },
};
use balsa::{LateInit, Obj, Session};
use clay_core::FastHashMap;
use index_vec::{IndexSlice, define_index_type};

define_index_type! {
    pub struct FnIdMethodIdx = u32;
}

// === Trait === //

impl TraitId {
    pub fn generic_trait_info(self, s: &Session) -> &TraitGenericInfo {
        todo!()
    }

    pub fn method_trait_info(&self, s: &Session) -> &TraitGenericInfo {
        todo!()
    }

    pub fn regular_generic_count(self, s: &Session) -> usize {
        self.generic_trait_info(s).regular_generic_count
    }

    pub fn inherits(self, s: &Session) -> SigTraitClauseList {
        todo!()
    }

    pub fn method_at_idx(self, s: &Session, idx: FnIdMethodIdx) -> FnId {
        todo!()
    }

    pub fn method_with_name(self, s: &Session, name: Symbol) -> Option<FnId> {
        todo!()
    }
}

#[derive(Debug, Clone)]
pub struct TraitGenericInfo {
    /// The number of generic parameters taken by this trait.
    pub regular_generic_count: usize,

    /// Maps associated type names to their generic parameter as bound in `generics`.
    pub associated_types: FastHashMap<Symbol, Obj<TypeGeneric>>,
}

#[derive(Debug, Clone)]
pub struct TraitMethodInfo {
    /// The set of methods defined by this trait.
    pub methods: Vec<FnId>,

    /// A map from method names to index.
    pub name_to_method: LateInit<FastHashMap<Symbol, u32>>,
}

// === Impl === //

impl ImplId {
    pub fn sig(self, s: &Session) -> ImplSig {
        todo!()
    }

    pub fn methods(self, s: &Session) -> &IndexSlice<FnIdMethodIdx, [Option<FnId>]> {
        todo!()
    }

    pub fn method_at_idx(self, s: &Session, idx: FnIdMethodIdx) -> Option<FnId> {
        todo!()
    }
}

#[derive(Debug, Copy, Clone)]
pub struct ImplSig {
    pub trait_: Option<SigTraitInstance>,
    pub target: SigTy,
}
