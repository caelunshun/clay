use crate::utils::salsa::with_attached_database_opt;
use compact_str::{CompactString, ToCompactString as _};
use salsa::Database;
use std::fmt;

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct Symbol<'db> {
    inner: SymbolInner<'db>,
}

impl fmt::Debug for Symbol<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return self.inner.0.fmt(f);
            };

            write!(f, "{}#", self.text(db))
        })
    }
}

impl fmt::Display for Symbol<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let db = db.expect("no database attached");

            f.write_str(self.text(db))
        })
    }
}

#[salsa::interned]
struct SymbolInner {
    #[returns(deref)]
    text: CompactString,
}

impl<'db> Symbol<'db> {
    pub fn new(db: &'db dyn Database, text: &str) -> Self {
        #[derive(Hash)]
        struct Meow<'a>(&'a str);

        impl salsa::Lookup<CompactString> for Meow<'_> {
            fn into_owned(self) -> CompactString {
                self.0.to_compact_string()
            }
        }

        impl salsa::HashEqLike<Meow<'_>> for CompactString {
            fn eq(&self, data: &Meow<'_>) -> bool {
                self.as_str() == data.0
            }
        }

        Self {
            inner: SymbolInner::new(db, Meow(text)),
        }
    }

    pub fn text(self, db: &'db dyn Database) -> &'db str {
        self.inner.text(db)
    }
}

#[macro_export]
macro_rules! symbol {
    ($db:expr, $text:expr) => {
        $crate::base::Symbol::new($db, const { $text })
    };
}
