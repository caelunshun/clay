use balsa::{Bulk, BulkBuilder, Session, bulk_pointee, salsa_value_caster};
use salsa::{Database, DatabaseImpl, SalsaValue};

#[derive(SalsaValue)]
pub struct Foo<'db> {
    bar: Option<Bulk<'db, Self>>,
}

bulk_pointee!(Foo<'db> => [no_eq]);

#[salsa::tracked]
fn make_bulk<'db>(db: &'db dyn Database) -> Bulk<'db, Foo<'db>> {
    Session::acquire(db, salsa_value_caster!(bulk<'db> Foo<'db>), |db| {
        let builder = BulkBuilder::new(db, "my values", 0);

        let bulk = builder.alloc(Foo { bar: None });

        dbg!(bulk.r(db).bar);

        use_bulk(db, UseBulk::new(db, bulk));

        bulk
    })
}

#[salsa::interned]
pub struct UseBulk<'db> {
    ptr: Bulk<'db, Foo<'db>>,
}

#[salsa::tracked]
fn use_bulk<'db>(db: &'db dyn Database, input: UseBulk<'db>) {
    Session::acquire(db, salsa_value_caster!(()), |db| {
        dbg!(input.ptr(db).r(db).bar);
    })
}

fn main() {
    let db = DatabaseImpl::new();

    db.attach(|db| {
        Session::acquire(db, salsa_value_caster!(()), |db| {
            let bulk = make_bulk(db);
            dbg!(bulk.r(db).bar);
            dbg!(&bulk.r(db).bar as *const _);

            let bulk = make_bulk(db);
            dbg!(bulk.r(db).bar);
            dbg!(&bulk.r(db).bar as *const _);

            use_bulk(db, UseBulk::new(db, bulk));
        });
    });
}
