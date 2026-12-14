use derive_where::derive_where;
use std::{marker::PhantomData, mem};

pub unsafe trait SalsaValueType: Sized + Copy + Default + 'static {
    type WithLt<'db>: 'db;

    unsafe fn upcast_lt<'src, 'dst>(self, orig: Self::WithLt<'src>) -> Self::WithLt<'dst> {
        unsafe {
            // Safety: guaranteed by safety requirements of `SalsaValueType`, which is derived
            // from the requirements of `SalsaValue`.
            mem::transmute(orig)
        }
    }

    fn downcast_lt<'src: 'dst, 'dst>(self, orig: Self::WithLt<'src>) -> Self::WithLt<'dst> {
        unsafe { self.upcast_lt(orig) }
    }
}

#[doc(hidden)]
pub mod salsa_value_type_internals {
    use super::*;

    #[rustfmt::skip]
    pub use crate::Obj;

    // Static
    #[derive_where(Copy, Clone)]
    pub struct SalsaValueTypeStatic<T: 'static> {
        _ty: PhantomData<fn(T) -> T>,
    }

    impl<T: 'static> Default for SalsaValueTypeStatic<T> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<T: 'static> SalsaValueTypeStatic<T> {
        pub const fn new() -> Self {
            Self { _ty: PhantomData }
        }
    }

    unsafe impl<T: 'static> SalsaValueType for SalsaValueTypeStatic<T> {
        type WithLt<'db> = T;
    }

    // HRTB
    #[derive_where(Copy, Clone)]
    pub struct SalsaValueTypeHrtb<T: ?Sized> {
        _ty: PhantomData<fn(T) -> T>,
    }

    pub trait SalsaValueTypeHrtbHelper<'db> {
        type Ty: 'db + salsa::SalsaValue;
    }

    impl<T: ?Sized> Default for SalsaValueTypeHrtb<T> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<T: ?Sized> SalsaValueTypeHrtb<T> {
        pub const fn new() -> Self {
            Self { _ty: PhantomData }
        }
    }

    unsafe impl<T> SalsaValueType for SalsaValueTypeHrtb<T>
    where
        T: ?Sized + 'static + for<'db> SalsaValueTypeHrtbHelper<'db>,
    {
        type WithLt<'db> = <T as SalsaValueTypeHrtbHelper<'db>>::Ty;
    }
}

#[macro_export]
macro_rules! salsa_value_type {
    (for<$lt:lifetime> $ty:ty) => {{
        const fn term() -> $crate::salsa_value_type_internals::SalsaValueTypeHrtb<
            dyn for<$lt> $crate::salsa_value_type_internals::SalsaValueTypeHrtbHelper<
                    $lt,
                    Ty = $ty,
                >,
        > {
            $crate::salsa_value_type_internals::SalsaValueTypeHrtb::new()
        }

        term()
    }};
    (obj<$lt:lifetime> $ty:ty) => {
        $crate::salsa_value_type!(for<$lt> $crate::salsa_value_type_internals::Obj<$lt, $ty>)
    };
    ($ty:ty) => {{
        const fn term() -> $crate::salsa_value_type_internals::SalsaValueTypeStatic<$ty> {
            $crate::salsa_value_type_internals::SalsaValueTypeStatic::new()
        }

        term()
    }};

    // Variants which can access generics in the parent scope but are more error-prone as such.
    (let for<$lt:lifetime> $ty:ty) => {
        const {
            $crate::salsa_value_type_internals::SalsaValueTypeHrtb::<
                dyn for<$lt> $crate::salsa_value_type_internals::SalsaValueTypeHrtbHelper<
                        $lt,
                        Ty = $ty,
                    >,
            >::new()
        }
    };
    (let obj<$lt:lifetime> $ty:ty) => {
        $crate::salsa_value_type!(let for<$lt> $crate::salsa_value_type_internals::Obj<$lt, $ty>)
    };
    (let $ty:ty) => {
        const { $crate::salsa_value_type_internals::SalsaValueTypeStatic::<$ty>::new() }
    };
}
