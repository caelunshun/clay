use crate::utils::bump::ScratchBump;
use balsa::Session;
use bumpalo::collections::Vec as BumpVec;
use salsa::{HashEqLike, Lookup, SalsaValue};
use std::hash;

// === Values === //

pub trait ValueIntern<'db>: 'db + Copy + hash::Hash + Eq {
    type Value: SalsaValue + Clone + hash::Hash + Eq;

    fn new(s: &'db Session, value: Self::Value) -> Self;

    fn r(self, s: &'db Session) -> &'db Self::Value;
}

pub trait ValueInternExt: Sized {
    fn intern<'db, O>(self, s: &'db Session) -> O
    where
        O: ValueIntern<'db, Value = Self>,
    {
        O::new(s, self)
    }
}

impl<T> ValueInternExt for T {}

#[doc(hidden)]
pub mod value_intern_inner {
    pub use super::ValueIntern;
    pub use balsa::Session;
    pub use salsa::interned;
}

#[macro_export]
macro_rules! value_intern {
    ($(
        $(#[$($attr:tt)*])*
        $vis:vis $name:ident <$lt:lifetime> = $ty:ty;
    )*) => {$(
        $(#[$($attr)*])*
        #[$crate::utils::salsa::value_intern_inner::interned(debug)]
        $vis struct $name<$lt> {
            $vis interned: $ty,
        }

        impl<$lt> $crate::utils::salsa::value_intern_inner::ValueIntern<$lt> for $name<$lt> {
            type Value = $ty;

            fn new(
                s: &$lt $crate::utils::salsa::value_intern_inner::Session,
                value: Self::Value,
            ) -> Self
            {
                Self::new(s, value)
            }

            fn r(self, s: &$lt $crate::utils::salsa::value_intern_inner::Session) -> &$lt Self::Value {
                self.interned(s)
            }
        }
    )*};
}

pub use value_intern;

// === Lists === //

pub trait ListIntern<'db>: 'db + Copy + hash::Hash + Eq {
    type Value: SalsaValue + Clone + hash::Hash + Eq;

    fn new<T>(s: &'db Session, values: T) -> Self
    where
        T: hash::Hash + Lookup<Vec<Self::Value>>,
        Vec<Self::Value>: HashEqLike<T>;

    fn r(self, s: &'db Session) -> &'db [Self::Value];

    fn new_empty(s: &'db Session) -> Self {
        Self::new(s, [])
    }

    fn new_slice(s: &'db Session, values: &[Self::Value]) -> Self {
        // TODO: perhaps only copy if necessary?
        Self::new_iter(s, values.iter().cloned())
    }

    fn new_iter(s: &'db Session, values: impl IntoIterator<Item = Self::Value>) -> Self {
        let scratch_bump = ScratchBump::default();
        let values = BumpVec::from_iter_in(values, &scratch_bump);

        #[derive(Hash)]
        struct BumpVecWrapper<'bump, T: 'bump>(BumpVec<'bump, T>);

        impl<T> Lookup<Vec<T>> for BumpVecWrapper<'_, T> {
            fn into_owned(self) -> Vec<T> {
                Vec::from_iter(self.0)
            }
        }

        impl<T: Eq> HashEqLike<BumpVecWrapper<'_, T>> for Vec<T> {
            fn eq(&self, data: &BumpVecWrapper<'_, T>) -> bool {
                self.as_slice() == data.0.as_slice()
            }
        }

        Self::new(s, BumpVecWrapper(values))
    }

    fn extend(self, s: &'db Session, extra: impl IntoIterator<Item = Self::Value>) -> Self {
        Self::new_iter(
            s,
            self.r(s).iter().cloned().chain(extra).collect::<Vec<_>>(),
        )
    }

    fn chain(self, s: &'db Session, other: Self) -> Self {
        self.extend(s, other.r(s).iter().cloned())
    }

    fn truncate_to_len(self, s: &'db Session, len: usize) -> Self {
        Self::new_iter(s, self.r(s).iter().cloned().take(len))
    }

    fn map<O: ListIntern<'db>>(self, s: &'db Session, f: impl FnMut(Self::Value) -> O::Value) -> O {
        O::new_iter(s, self.r(s).iter().cloned().map(f))
    }
}

pub trait ListInternExt: Sized {
    fn intern_iter<'db, O>(self, s: &'db Session) -> O
    where
        Self: IntoIterator<Item = O::Value>,
        O: ListIntern<'db>,
    {
        O::new_iter(s, self)
    }

    fn intern_single<'db, O>(self, s: &'db Session) -> O
    where
        Self: SalsaValue + Clone + hash::Hash + Eq,
        O: ListIntern<'db, Value = Self>,
    {
        O::new(s, [self])
    }
}

impl<T> ListInternExt for T {}

#[doc(hidden)]
pub mod list_intern_inner {
    pub use super::ListIntern;
    pub use balsa::Session;
    pub use salsa::{HashEqLike, Lookup, interned};
    pub use std::{hash::Hash, vec::Vec};
}

#[macro_export]
macro_rules! list_intern {
    ($(
        $(#[$($attr:tt)*])*
        $vis:vis $name:ident<$lt:lifetime> = $ty:ty;
    )*) => {$(
        $(#[$($attr)*])*
        #[$crate::utils::salsa::list_intern_inner::interned(debug)]
        $vis struct $name<$lt> {
            #[returns(deref)]
            $vis elems: $crate::utils::salsa::list_intern_inner::Vec<$ty>,
        }

        impl<$lt> $crate::utils::salsa::list_intern_inner::ListIntern<$lt> for $name<$lt> {
            type Value = $ty;

            fn new<T>(
                s: &$lt $crate::utils::salsa::list_intern_inner::Session,
                values: T,
            ) -> Self
            where
                T:
                    $crate::utils::salsa::list_intern_inner::Hash
                    + $crate::utils::salsa::list_intern_inner::Lookup<$crate::utils::salsa::list_intern_inner::Vec<Self::Value>>,
                $crate::utils::salsa::list_intern_inner::Vec<Self::Value>: $crate::utils::salsa::list_intern_inner::HashEqLike<T>,
            {
                Self::new(s, values)
            }

            fn r(self, s: &$lt $crate::utils::salsa::list_intern_inner::Session) -> &$lt [Self::Value] {
                self.elems(s)
            }
        }
    )*};
}

pub use list_intern;
