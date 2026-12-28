//! Balsa: **B**atched object allocations for S**alsa**.

mod builder;
mod late_init;
mod obj;
mod pointee;
mod serde_static;
mod session;
mod split_query;

pub use self::{
    builder::ObjBuilder,
    late_init::LateInit,
    obj::{KeyedObj, Obj, ObjIterExt, ObjList, ObjOwner, ObjPtrIterExt, ObjPtrList, ObjSlot},
    pointee::{ObjKey, ObjPointee, obj_pointee_internals},
    serde_static::{SerdeStatic, serde_static_internals},
    session::Session,
    split_query::split_query_internals,
};

#[cfg(test)]
mod tests {
    use crate::Session;
    use salsa::{Database, DatabaseImpl};

    #[test]
    fn session_attach() {
        let db = DatabaseImpl::new();

        Session::with_opt_attached(|v| assert!(v.is_none()));

        Session::acquire(&db, |s| {
            Session::with_opt_attached(|v| assert!(v.is_some()));

            #[salsa::tracked]
            fn meow(db: &dyn Database) {
                Session::with_opt_attached(|v| assert!(v.is_none()));

                Session::acquire(db, |_s| {
                    Session::with_opt_attached(|v| assert!(v.is_some()));
                });

                Session::with_opt_attached(|v| assert!(v.is_none()));
            }

            meow(s.db());

            Session::with_opt_attached(|v| assert!(v.is_some()));
        });
    }
}
