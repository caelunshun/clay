use balsa::{Bulk, BulkBuilder, Session, bulk_pointee, salsa_value_caster};
use salsa::{Database, SalsaValue};

#[derive(SalsaValue)]
pub struct Foo<'db> {
    bar: Option<Bulk<'db, Self>>,
}

bulk_pointee!(Foo<'db> => [no_eq]);

fn main() {}

#[salsa::tracked]
fn make_bulk<'db>(db: &'db dyn Database) -> Bulk<'db, Foo<'db>> {
    Session::acquire(db, salsa_value_caster!(bulk<'db> Foo<'db>), |db| {
        let builder = BulkBuilder::new(db, "my values", 0);

        let foo = builder.alloc(Foo { bar: None });

        foo.r(db).bar;

        foo
    })
}
