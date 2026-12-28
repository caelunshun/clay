use crate::{
    hir_builder::queries::q0_def_resolve::ast_for_trait,
    syntax::{defs2::GenericOwnerId, types::GenericBinder},
};
use balsa::{Obj, Session};
use salsa::Database;

#[salsa::tracked(returns(copy))]
pub fn generic_binder(db: &dyn Database, def: GenericOwnerId) -> Obj<GenericBinder> {
    Session::acquire(db, |s| match def {
        GenericOwnerId::Trait(id) => {
            let ast = ast_for_trait(s.db(), id);

            todo!()
        }
        GenericOwnerId::Struct(struct_id) => todo!(),
        GenericOwnerId::Enum(enum_id) => todo!(),
        GenericOwnerId::Fn(fn_id) => todo!(),
        GenericOwnerId::TypeAlias(type_alias_id) => todo!(),
    })
}
