//! Balsa: **B**atched object allocations for S**alsa**.

mod builder;
mod late_init;
mod obj;
mod pointee;
mod session;
mod value_type;

pub use self::{
    builder::ObjBuilder,
    late_init::LateInit,
    obj::{KeyedObj, Obj, ObjIterExt, ObjList, ObjOwner, ObjPtrIterExt, ObjPtrList, ObjSlot},
    pointee::{ObjKey, ObjPointee, obj_pointee_internals},
    session::Session,
    value_type::{SalsaValueType, salsa_value_type_internals},
};

#[cfg(test)]
mod tests {
    use crate::{Session, salsa_value_type};
    use salsa::{Database, DatabaseImpl};

    #[test]
    fn session_attach() {
        let db = DatabaseImpl::new();

        Session::with_opt_attached(|v| assert!(v.is_none()));

        Session::acquire(&db, salsa_value_type!(()), |db| {
            Session::with_opt_attached(|v| assert!(v.is_some()));

            #[salsa::tracked]
            fn meow(db: &dyn Database) {
                Session::with_opt_attached(|v| assert!(v.is_none()));

                Session::acquire(db, salsa_value_type!(()), |_db| {
                    Session::with_opt_attached(|v| assert!(v.is_some()));
                });

                Session::with_opt_attached(|v| assert!(v.is_none()));
            }

            meow(db);

            Session::with_opt_attached(|v| assert!(v.is_some()));
        });
    }
}
