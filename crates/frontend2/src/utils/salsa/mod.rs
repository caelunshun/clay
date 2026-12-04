use salsa::Database;
use std::fmt;

pub fn with_attached_database_opt<R>(f: impl FnOnce(Option<&dyn Database>) -> R) -> R {
    let mut f = Some(f);

    match salsa::with_attached_database(|db| f.take().unwrap()(Some(db))) {
        Some(res) => res,
        None => f.take().unwrap()(None),
    }
}

pub fn with_attached_database_assert<R>(f: impl FnOnce(&dyn Database) -> R) -> R {
    salsa::with_attached_database(f).expect("no attached database")
}

pub fn debug_fmt_salsa_id(
    f: &mut fmt::Formatter,
    name: &str,
    target: salsa::Id,
    handler: impl FnOnce(&mut fmt::Formatter<'_>, &dyn Database) -> fmt::Result,
) -> fmt::Result {
    with_attached_database_opt(|db| {
        if let Some(db) = db {
            handler(f, db)
        } else {
            f.debug_struct(name)
                .field("[salsa id]", &target)
                .finish_non_exhaustive()
        }
    })
}
