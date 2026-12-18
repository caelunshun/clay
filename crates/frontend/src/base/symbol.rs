use crate::utils::salsa::{debug_fmt_salsa_id, with_attached_database_assert};
use balsa::Session;
use compact_str::{CompactString, ToCompactString as _};
use salsa::Database;
use std::fmt::{self, Write};

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct Symbol {
    inner: SymbolInner,
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_fmt_salsa_id(f, "Symbol", self.inner.0, |f, db| {
            f.write_str(self.text(db))?;
            f.write_char('#')?;
            Ok(())
        })
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_assert(|db| f.write_str(self.text(db)))
    }
}

#[salsa::interned(no_lifetime)]
struct SymbolInner {
    #[returns(deref)]
    text: CompactString,
}

impl Symbol {
    pub fn new(text: &str) -> Self {
        #[derive(Hash)]
        struct StrHasher<'a>(&'a str);

        impl salsa::Lookup<CompactString> for StrHasher<'_> {
            fn into_owned(self) -> CompactString {
                self.0.to_compact_string()
            }
        }

        impl salsa::HashEqLike<StrHasher<'_>> for CompactString {
            fn eq(&self, data: &StrHasher<'_>) -> bool {
                self.as_str() == data.0
            }
        }

        Session::with_attached(|s| Self {
            inner: SymbolInner::new(s.db(), StrHasher(text)),
        })
    }

    pub fn text(self, db: &dyn Database) -> &str {
        self.inner.text(db)
    }
}

#[macro_export]
macro_rules! symbol {
    ($text:expr) => {
        $crate::base::Symbol::new(const { $text })
    };
}

pub use symbol;
