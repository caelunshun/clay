use balsa::{
    LateInit, Obj, ObjBuilder, ObjIterExt, ObjPointee, ObjPtrIterExt as _, Session, obj_pointee,
    salsa_value_type,
};
use salsa::{Database, DatabaseImpl, SalsaValue};

#[derive(Debug, SalsaValue)]
pub struct Foo<'db> {
    bar: Option<Obj<'db, Foo<'db>>>,
    baz: LateInit<u32>,
}

obj_pointee!(Foo<'db> => [no_eq]);

#[salsa::tracked]
fn make_obj<'db>(db: &'db dyn Database) -> Obj<'db, Foo<'db>> {
    Session::acquire(db, salsa_value_type!(obj<'db> Foo<'db>), |db| {
        let builder = ObjBuilder::new(db, "my values", 0);

        let obj = Foo {
            bar: None,
            baz: LateInit::uninit(db),
        }
        .alloc_obj(&builder);

        let meow = [obj].alloc_ptr_objs(&builder);
        let mew = [Foo {
            bar: None,
            baz: LateInit::new(1),
        }]
        .alloc_objs(&builder);

        dbg!(meow.r(db));
        dbg!(mew.r(db));

        LateInit::init(db, &obj.r(db).baz, 1);
        dbg!(*obj.r(db).baz);

        obj
    })
}

#[salsa::interned]
pub struct UseObj<'db> {
    ptr: Obj<'db, Foo<'db>>,
}

#[salsa::tracked]
fn use_obj<'db>(db: &'db dyn Database, input: UseObj<'db>) {
    Session::acquire(db, salsa_value_type!(()), |db| {
        dbg!(&input.ptr(db).r(db).bar);
    })
}

fn main() {
    let db = DatabaseImpl::new();

    db.attach(|db| {
        Session::acquire(db, salsa_value_type!(()), |db| {
            let obj = make_obj(db);
            dbg!(&obj.r(db).bar);
            dbg!(&obj.r(db).bar as *const _);

            let obj = make_obj(db);
            dbg!(&obj.r(db).bar);
            dbg!(&obj.r(db).bar as *const _);

            use_obj(db, UseObj::new(db, obj));
        });
    });
}
