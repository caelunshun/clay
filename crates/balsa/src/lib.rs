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
    use crate::{KeyedObj, LateInit, Obj, ObjPointee, Session, obj_pointee, salsa_value_type};
    use salsa::{Database, DatabaseImpl, SalsaValue};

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

    #[expect(unused)]
    const _: () = {
        #[derive(SalsaValue)]
        pub struct Foo<'db> {
            db: Option<KeyedObj<'db, Foo<'db>, <Foo<'static> as ObjPointee<'static>>::ValueKey>>,
        }

        obj_pointee!(Foo<'db> => [no_eq]);

        fn covariance<'a: 'b, 'b>(foo: Obj<'a, Foo<'a>>) {
            let foo: Obj<'b, Foo<'b>> = foo;
        }
    };

    #[expect(unused)]
    const _: () = {
        #[derive(SalsaValue)]
        pub struct Foo<'db> {
            db: LateInit<KeyedObj<'db, Foo<'db>, <Foo<'static> as ObjPointee<'static>>::ValueKey>>,
        }

        obj_pointee!(Foo<'db> => [no_eq]);

        fn covariance<'a: 'b, 'b>(foo: Obj<'a, Foo<'a>>) {
            let foo: Obj<'b, Foo<'b>> = foo.downcast_lt();
        }
    };
}
