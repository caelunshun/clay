use balsa::Session;
use salsa::{HashEqLike, Lookup, SalsaValue};
use std::hash;

pub trait InternList<'db>: 'db + Copy + hash::Hash + Eq {
    type Value: SalsaValue + Copy + hash::Hash + Eq;

    fn new<T>(db: &'db Session, values: T) -> Self
    where
        T: hash::Hash + Lookup<Vec<Self::Value>>,
        Vec<Self::Value>: HashEqLike<T>;

    fn elems(self, db: &'db Session) -> &'db [Self::Value];

    fn new_iter(db: &'db Session, values: impl IntoIterator<Item = Self::Value>) -> Self {
        Self::new(db, values.into_iter().collect::<Vec<_>>())
    }

    fn extend(self, db: &'db Session, extra: impl IntoIterator<Item = Self::Value>) -> Self {
        Self::new_iter(
            db,
            self.elems(db)
                .iter()
                .copied()
                .chain(extra)
                .collect::<Vec<_>>(),
        )
    }

    fn truncate_to_len(self, db: &'db Session, len: usize) -> Self {
        Self::new_iter(db, self.elems(db).iter().copied().take(len))
    }

    fn map<O: InternList<'db>>(
        self,
        db: &'db Session,
        f: impl FnMut(Self::Value) -> O::Value,
    ) -> O {
        O::new_iter(db, self.elems(db).iter().copied().map(f))
    }
}

#[doc(hidden)]
pub mod intern_list_inner {
    pub use super::InternList;
    pub use balsa::Session;
    pub use salsa::{HashEqLike, Lookup, interned};
    pub use std::{hash::Hash, vec::Vec};
}

#[macro_export]
macro_rules! intern_list {
    ($(
        $(#[$($attr:tt)*])*
        $vis:vis $name:ident = $ty:ty;
    )*) => {$(
        $(#[$($attr)*])*
        #[$crate::utils::salsa::intern_list_inner::interned(debug)]
        $vis struct $name<'db> {
            #[returns(deref)]
            $vis elems: $crate::utils::salsa::intern_list_inner::Vec<$ty>,
        }

        impl<'db> $crate::utils::salsa::intern_list_inner::InternList<'db> for $name<'db> {
            type Value = $ty;

            fn new<T>(
                db: &'db $crate::utils::salsa::intern_list_inner::Session,
                values: T,
            ) -> Self
            where
                T:
                    $crate::utils::salsa::intern_list_inner::Hash
                    + $crate::utils::salsa::intern_list_inner::Lookup<$crate::utils::salsa::intern_list_inner::Vec<Self::Value>>,
                $crate::utils::salsa::intern_list_inner::Vec<Self::Value>: $crate::utils::salsa::intern_list_inner::HashEqLike<T>,
            {
                Self::new(db, values)
            }

            fn elems(
                self,
                db: &'db $crate::utils::salsa::intern_list_inner::Session,
            ) -> &'db [Self::Value] {
                self.elems(db)
            }
        }
    )*};
}

pub use intern_list;
