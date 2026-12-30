use crate::{
    base::Symbol,
    syntax::{
        defs::{FnId, TraitId},
        types::{GenericBinder, SigTraitClauseList, TypeGeneric},
    },
};
use balsa::{LateInit, Obj};
use clay_core::FastHashMap;

#[derive(Debug, Clone)]
pub struct TraitBody {
    /// The item defining this trait.
    pub item: TraitId,

    /// The set of parameter generics and associated types defined by this trait. This list starts
    /// with a `regular_generic_count` number of generic parameters followed by associated types.
    pub generics: Obj<GenericBinder>,

    /// The set of traits inherited by the current trait.
    pub inherits: SigTraitClauseList,

    /// The number of generic parameters taken by this trait.
    pub regular_generic_count: LateInit<u32>,

    /// Maps associated type names to their generic parameter as bound in `generics`.
    pub associated_types: FastHashMap<Symbol, Obj<TypeGeneric>>,

    /// The set of methods defined by this trait.
    pub methods: Vec<FnId>,

    /// A map from method names to index.
    pub name_to_method: LateInit<FastHashMap<Symbol, u32>>,
}

balsa::obj_pointee!(TraitBody => [no_eq]);

#[derive(Debug, Clone)]
pub struct ImplItem {
    pub item: Obj<Item>,
    pub generics: Obj<GenericBinder>,
    pub trait_: LateInit<Option<SigTraitInstance>>,
    pub target: LateInit<SigTy>,
    pub methods: LateInit<Vec<Option<Obj<FnDef>>>>,
}

balsa::obj_pointee!(ImplItem => [no_eq]);
