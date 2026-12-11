use crate::{
    base::Symbol,
    syntax::types::{AdtItem, Mutability, SimpleTyKind, TraitItem},
};
use balsa::Obj;
use salsa::SalsaValue;

#[salsa::interned(debug)]
pub struct TyShapeList<'db> {
    #[returns(deref)]
    pub elems: Vec<TyShape<'db>>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum TyShape<'db> {
    Hole,
    Solid(SolidTyShape<'db>),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SolidTyShape<'db> {
    pub kind: SolidTyShapeKind<'db>,
    pub children: TyShapeList<'db>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum SolidTyShapeKind<'db> {
    /// A top-level impl-cache type indicating the implementation of a trait.
    ///
    /// The type's children are organized into two parts:
    ///
    /// - The first child is the target type.
    /// - The remaining `trait_def.regular_generic_count` child types (minus the number of region
    ///   generics) represent the trait arguments.
    ///
    TraitImpl(Obj<'db, TraitItem<'db>>),

    /// A top-level impl-cache type indicating the implementation of a specific method in an inherent
    /// `impl` block. This type has exactly one child type indicating the *receiver target*.
    InherentMethodImpl(Symbol<'db>),

    /// A top-level impl-cache type indicating the implementation of a specific associated function
    /// in an inherent `impl` block. This type has exactly one child type indicating the *self
    /// type*.
    InherentFunctionImpl(Symbol<'db>),

    Simple(SimpleTyKind),
    Reference(Mutability),
    Adt(Obj<'db, AdtItem<'db>>),
    Trait,
    Tuple(u32),

    /// No need to specialize in an efficient manner because `impl`s naming these types are not
    /// possible.
    FnDef,
}
