use crate::syntax::{defs::GenericOwnerId, types::GenericBinder};
use balsa::{Obj, Session};
use salsa::Database;

balsa::split_query! {
    pub tracked[returns(copy)] fn lookup_def_generics(
        db: &dyn Database,
        owner: GenericOwnerId,
    ) -> Obj<GenericBinder>;
}

impl GenericOwnerId {
    pub fn generics(self, s: &Session) -> Obj<GenericBinder> {
        lookup_def_generics(s.db(), self)
    }
}
