use clay_core::FastHashMap;
use derive_where::derive_where;
use salsa::{
    Database,
    plumbing::{Zalsa, ZalsaDatabase, ZalsaLocal},
};
use std::{
    cell::{Cell, RefCell},
    fmt,
    marker::PhantomData,
    mem,
    num::NonZeroU64,
    ptr::NonNull,
    rc::Rc,
};

// === Caster === //

pub unsafe trait SalsaValueCaster: Sized + Copy + Default + 'static {
    type WithLt<'db>: 'db;

    fn adjust_lt<'src, 'dst>(self, orig: Self::WithLt<'src>) -> Self::WithLt<'dst> {
        unsafe {
            // Safety: guaranteed by safety requirements of `SalsaValueCaster`, which is derived
            // from the requirements of `SalsaValue`.
            mem::transmute(orig)
        }
    }
}

#[doc(hidden)]
pub mod salsa_value_caster_internals {
    use super::*;

    // Static
    #[derive_where(Copy, Clone)]
    pub struct SalsaValueCasterStatic<T: 'static> {
        _ty: PhantomData<fn(T) -> T>,
    }

    impl<T: 'static> Default for SalsaValueCasterStatic<T> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<T: 'static> SalsaValueCasterStatic<T> {
        pub const fn new() -> Self {
            Self { _ty: PhantomData }
        }
    }

    unsafe impl<T: 'static> SalsaValueCaster for SalsaValueCasterStatic<T> {
        type WithLt<'db> = T;
    }

    // HRTB
    #[derive_where(Copy, Clone)]
    pub struct SalsaValueCasterHrtb<T: ?Sized> {
        _ty: PhantomData<fn(T) -> T>,
    }

    pub trait SalsaValueCasterHrtbHelper<'db> {
        type Ty: 'db + salsa::SalsaValue;
    }

    impl<T: ?Sized> Default for SalsaValueCasterHrtb<T> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<T: ?Sized> SalsaValueCasterHrtb<T> {
        pub const fn new() -> Self {
            Self { _ty: PhantomData }
        }
    }

    unsafe impl<T> SalsaValueCaster for SalsaValueCasterHrtb<T>
    where
        T: ?Sized + 'static + for<'db> SalsaValueCasterHrtbHelper<'db>,
    {
        type WithLt<'db> = <T as SalsaValueCasterHrtbHelper<'db>>::Ty;
    }
}

#[macro_export]
macro_rules! salsa_value_caster {
    (for<$lt:lifetime> $ty:ty) => {
        const {
            $crate::salsa_value_caster_internals::SalsaValueCasterHrtb::<
                dyn for<$lt> $crate::salsa_value_caster_internals::SalsaValueCasterHrtbHelper<
                        $lt,
                        Ty = $ty,
                    >,
            >::new()
        }
    };
    ($ty:ty) => {
        const { $crate::salsa_value_caster_internals::SalsaValueCasterStatic::<$ty>::new() }
    };
}

// === Session === //

pub struct Session {
    db: NonNull<dyn Database>,
    cache_tag: NonZeroU64,
    to_publish: RefCell<FastHashMap<salsa::Id, Rc<()>>>,
}

impl fmt::Debug for Session {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Session").finish_non_exhaustive()
    }
}

impl Session {
    pub fn acquire<'db, R>(
        db: &'db dyn Database,
        caster: R,
        f: impl for<'s> FnOnce(&'s Session) -> R::WithLt<'s>,
    ) -> R::WithLt<'db>
    where
        R: SalsaValueCaster,
    {
        let session = Session {
            db: NonNull::from(db),
            cache_tag: Self::next_tls_cache_tag(),
            to_publish: RefCell::new(FastHashMap::default()),
        };

        caster.adjust_lt(f(&session))
    }

    fn next_tls_cache_tag() -> NonZeroU64 {
        thread_local! {
            static GENERATOR: Cell<u64> = const { Cell::new(1) };
        }

        GENERATOR.with(|generator| {
            let old = generator.get();
            generator.set(old.checked_add(1).expect("generated too many IDs"));
            NonZeroU64::new(old).unwrap()
        })
    }

    fn db(&self) -> &dyn Database {
        unsafe { self.db.as_ref() }
    }
}

// Safety: we never hand out instances of `Session` to the user.
unsafe impl Send for Session {}

// Safety: provided by extended `dyn Database` instance.
unsafe impl ZalsaDatabase for Session {
    fn zalsa(&self) -> &Zalsa {
        self.db().zalsa()
    }

    fn zalsa_mut(&mut self) -> &mut Zalsa {
        unreachable!()
    }

    fn zalsa_local(&self) -> &ZalsaLocal {
        self.db().zalsa_local()
    }
}

impl salsa::Database for Session {}

impl Drop for Session {
    fn drop(&mut self) {
        todo!()
    }
}

// === Bulk === //

// === Demo === //

mod demo {
    use crate::Session;

    #[salsa::tracked]
    pub struct MyId<'db> {}

    #[salsa::tracked]
    pub fn meow<'db>(db: &'db dyn salsa::Database) -> MyId<'db> {
        Session::acquire(db, salsa_value_caster!(for<'db2> MyId<'db2>), |s| {
            println!("Hello!");

            MyId::new(s)
        })
    }
}
