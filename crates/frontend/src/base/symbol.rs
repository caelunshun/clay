use crate::utils::salsa::{debug_fmt_salsa_id, with_attached_database_assert};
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
    pub fn new(db: &dyn Database, text: &str) -> Self {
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

    pub fn text(self, db: &dyn Database) -> &str {
        self.inner.text(db)
    }
}

#[doc(hidden)]
pub mod symbol_internals {
    pub use super::symbol;
    pub use balsa::Session;
}

#[macro_export]
macro_rules! symbol {
    ($text:expr) => {
        $crate::base::symbol_internals::Session::with_attached(|s| {
            $crate::base::Symbol::new(s, const { $text })
        })
    };
}

pub use symbol;
