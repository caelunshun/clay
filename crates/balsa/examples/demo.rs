use balsa::{
    LateInit, Obj, ObjBuilder, ObjIterExt, ObjPointee, ObjPtrIterExt as _, Session, obj_pointee,
};
use salsa::{Database, DatabaseImpl};

#[derive(Debug)]
pub struct Foo {
    bar: Option<Obj<Foo>>,
    baz: LateInit<u32>,
}

obj_pointee!(Foo => [no_eq]);

#[salsa::tracked]
fn make_obj(db: &dyn Database) -> Obj<Foo> {
    Session::acquire(db, |s| {
        let builder = ObjBuilder::new(s, "my values", 0);

        let obj = Foo {
            bar: None,
            baz: LateInit::uninit(),
        }
        .alloc_obj(&builder);

        let meow = [obj].alloc_ptr_objs(&builder);
        let mew = [Foo {
            bar: None,
            baz: LateInit::new(1),
        }]
        .alloc_objs(&builder);

        dbg!(meow.r(s));
        dbg!(mew.r(s));

        LateInit::init(&obj.r(s).baz, 1);
        dbg!(*obj.r(s).baz);

        obj
    })
}

#[salsa::interned(no_lifetime)]
pub struct UseObj {
    ptr: Obj<Foo>,
}

#[salsa::tracked]
fn use_obj(db: &dyn Database, input: UseObj) {
    Session::acquire(db, |s| {
        dbg!(&input.ptr(s.db()).r(s).bar);
    })
}

fn main() {
    let db = DatabaseImpl::new();

    db.attach(|db| {
        Session::acquire(db, |s| {
            let obj = make_obj(s.db());
            dbg!(&obj.r(s).bar);
            dbg!(&obj.r(s).bar as *const _);

            let obj = make_obj(s.db());
            dbg!(&obj.r(s).bar);
            dbg!(&obj.r(s).bar as *const _);

            use_obj(s.db(), UseObj::new(s.db(), obj));
        });
    });
}
