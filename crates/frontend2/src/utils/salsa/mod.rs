pub fn with_attached_database_opt<R>(f: impl FnOnce(Option<&dyn salsa::Database>) -> R) -> R {
    let mut f = Some(f);

    match salsa::with_attached_database(|db| f.take().unwrap()(Some(db))) {
        Some(res) => res,
        None => f.take().unwrap()(None),
    }
}
