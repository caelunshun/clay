use clay_frontend2::base::FileId;
use salsa::DatabaseImpl;
use std::path::PathBuf;

fn main() {
    let db = DatabaseImpl::new();

    let file = FileId::new(&db, PathBuf::new(), "Meow".to_string());
}
