use bumpalo::Bump;
use clay_core::FastHashMap;
use derive_where::derive_where;
use salsa::{
    Database, SalsaValue,
    plumbing::{Zalsa, ZalsaDatabase, ZalsaLocal},
};
use std::{
    any::TypeId,
    cell::{Cell, RefCell},
    fmt,
    marker::PhantomData,
    mem,
    num::NonZeroU64,
    ptr::NonNull,
    rc::Rc,
    thread::LocalKey,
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

    #[rustfmt::skip]
    pub use crate::Bulk;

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
    (for<$lt:lifetime> $ty:ty) => {{
        const fn term() -> $crate::salsa_value_caster_internals::SalsaValueCasterHrtb<
            dyn for<$lt> $crate::salsa_value_caster_internals::SalsaValueCasterHrtbHelper<
                    $lt,
                    Ty = $ty,
                >,
        > {
            $crate::salsa_value_caster_internals::SalsaValueCasterHrtb::new()
        }

        term()
    }};
    (bulk<$lt:lifetime> $ty:ty) => {
        $crate::salsa_value_caster!(for<$lt> $crate::salsa_value_caster_internals::Bulk<$lt, $ty>)
    };
    ($ty:ty) => {{
        const fn term() -> $crate::salsa_value_caster_internals::SalsaValueCasterStatic<$ty> {
            $crate::salsa_value_caster_internals::SalsaValueCasterStatic::new()
        }

        term()
    }};

    // Variants which can access generics in the parent scope but are more error-prone as such.
    (let for<$lt:lifetime> $ty:ty) => {
        const {
            $crate::salsa_value_caster_internals::SalsaValueCasterHrtb::<
                dyn for<$lt> $crate::salsa_value_caster_internals::SalsaValueCasterHrtbHelper<
                        $lt,
                        Ty = $ty,
                    >,
            >::new()
        }
    };
    (let bulk<$lt:lifetime> $ty:ty) => {
        $crate::salsa_value_caster!(let for<$lt> $crate::salsa_value_caster_internals::Bulk<$lt, $ty>)
    };
    (let $ty:ty) => {
        const { $crate::salsa_value_caster_internals::SalsaValueCasterStatic::<$ty>::new() }
    };
}

// === Session === //

pub struct Session {
    db: NonNull<dyn Database>,
    cache_tag: NonZeroU64,
    builders: RefCell<FastHashMap<salsa::Id, Rc<BuilderInner>>>,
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
            builders: RefCell::new(FastHashMap::default()),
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

#[salsa::tracked]
pub struct BulkOwner<'db> {
    #[returns(copy)]
    namespace: u64,

    #[tracked]
    #[returns(deref)]
    pub friendly_name: String,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct BulkSlot(u32);

impl BulkSlot {
    pub const fn new_usize(idx: usize) -> Option<Self> {
        const {
            assert!(
                mem::size_of::<usize>() >= mem::size_of::<u32>(),
                "16-bit platforms not supported (does salsa even support those?)",
            );
        }

        if idx <= u32::MAX as usize {
            Some(Self(idx as u32))
        } else {
            None
        }
    }

    pub const fn new_u32(idx: u32) -> Self {
        BulkSlot(idx)
    }

    pub const fn as_u32(self) -> u32 {
        self.0
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive_where(Copy, Clone, Hash, Eq, PartialEq)]
#[derive(SalsaValue)]
pub struct Bulk<'db, T> {
    // Make `T` covariant.
    _ty: PhantomData<fn(T)>,
    owner: BulkOwner<'db>,
    slot: BulkSlot,
}

impl<T> fmt::Debug for Bulk<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        todo!()
    }
}

impl<'db, T> Bulk<'db, T> {
    pub fn new(builder: &BulkBuilder<'db>, value: T) -> Self
    where
        T: BulkPointee<'db>,
    {
        builder.alloc(value)
    }

    pub const fn from_parts(owner: BulkOwner<'db>, slot: BulkSlot) -> Self {
        Self {
            _ty: PhantomData,
            owner,
            slot,
        }
    }

    pub const fn owner(self) -> BulkOwner<'db> {
        self.owner
    }

    pub const fn slot(self) -> BulkSlot {
        self.slot
    }

    pub fn r(self, db: &'db Session) -> &'db T
    where
        T: BulkPointee<'db>,
    {
        todo!()
    }
}

// === Builder === //

pub struct BulkBuilder<'db> {
    db: &'db Session,
    inner: Rc<BuilderInner>,
}

struct BuilderInner {
    owner: salsa::Id,
    tmp_bump: Bump,
    entries: RefCell<FastHashMap<TypeId, BuilderEntry>>,
}

struct BuilderEntry {
    specify_fn: unsafe fn(db: *const dyn Database, owner: salsa::Id, values: &[*const ()]),
    values: Vec<*const ()>,
}

impl fmt::Debug for BulkBuilder<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BulkBuilder").finish_non_exhaustive()
    }
}

impl<'db> BulkBuilder<'db> {
    pub fn new(db: &'db Session, friendly_name: impl fmt::Display, namespace: u64) -> Self {
        let owner = BulkOwner::new(db, namespace, friendly_name.to_string());

        todo!()
    }

    pub fn db(&self) -> &'db Session {
        self.db
    }

    pub fn owner(&self) -> BulkOwner<'db> {
        BulkOwner(self.inner.owner, PhantomData)
    }

    pub fn alloc<T>(&self, value: T) -> Bulk<'db, T>
    where
        T: BulkPointee<'db>,
    {
        todo!()
    }
}

// === Pointee === //

mod bulk_pointee_pip {
    use super::*;

    pub struct BulkTlsCache {
        pub(super) value: Cell<Option<BulkTlsCacheInner>>,
    }

    #[derive(Copy, Clone)]
    pub(super) struct BulkTlsCacheInner {
        pub(super) generation: NonZeroU64,
        pub(super) owner: salsa::Id,
        pub(super) slice_base: NonNull<()>,
        pub(super) slice_len: usize,
    }

    pub unsafe trait BulkPointeeInternal<'db>: 'db + Sized + Send + Sync {
        const KEY: TypeId;
        const TLS_CACHE: LocalKey<BulkTlsCache>;

        fn specify(db: &'db dyn Database, owner: BulkOwner<'db>, values: Vec<Self>);

        fn resolve(db: &'db dyn Database, owner: BulkOwner<'db>) -> &'db [Self];
    }
}

pub trait BulkPointee<'db>:
    'db + Sized + Send + Sync + bulk_pointee_pip::BulkPointeeInternal<'db>
{
    fn alloc_bulk(self, builder: &BulkBuilder<'db>) -> Bulk<'db, Self> {
        builder.alloc(self)
    }
}

#[doc(hidden)]
pub mod bulk_pointee_internals {
    use std::cell::Cell;

    // Caelum, why must you curse me with such terrible import formatting rules?
    #[rustfmt::skip]
    pub use {
        crate::{
            BulkOwner,
            BulkPointee,
            bulk_pointee_pip::{BulkPointeeInternal, BulkTlsCache},
        },
        salsa,
        std::{
            thread_local,
            unreachable,
            any::TypeId,
            thread::LocalKey,
            vec::Vec,
        },
    };

    pub const fn new_cache() -> BulkTlsCache {
        BulkTlsCache {
            value: Cell::new(None),
        }
    }
}

#[macro_export]
macro_rules! bulk_pointee {
    ($($ty:ty $(=> [$($attr:tt)*])?),* $(,)?) => {$(
        const _: () = {
            #[$crate::bulk_pointee_internals::salsa::tracked(
                specify,
                returns(deref),
                self_ty = $ty,
                $($($attr)*)?
            )]
            fn query<'db>(
                db: &'db dyn $crate::bulk_pointee_internals::salsa::Database,
                owner: $crate::bulk_pointee_internals::BulkOwner<'db>,
            ) -> $crate::bulk_pointee_internals::Vec<$ty> {
                _ = (db, owner);
                $crate::bulk_pointee_internals::unreachable!("created owner without publishing?");
            }

            unsafe impl<'db> $crate::bulk_pointee_internals::BulkPointeeInternal<'db> for $ty {
                const KEY: $crate::bulk_pointee_internals::TypeId = {
                    struct Anon;

                    $crate::bulk_pointee_internals::TypeId::of::<Anon>()
                };

                const TLS_CACHE: $crate::bulk_pointee_internals::LocalKey<
                    $crate::bulk_pointee_internals::BulkTlsCache,
                > = {
                    $crate::bulk_pointee_internals::thread_local! {
                        static TLS_CACHE: $crate::bulk_pointee_internals::BulkTlsCache = const {
                            $crate::bulk_pointee_internals::new_cache()
                        }
                    }

                    TLS_CACHE
                };

                fn specify(
                    db: &'db dyn $crate::bulk_pointee_internals::salsa::Database,
                    owner: $crate::bulk_pointee_internals::BulkOwner<'db>,
                    values: $crate::bulk_pointee_internals::Vec<Self>,
                ) {
                    query::specify(db, owner, values)
                }

                fn resolve(
                    db: &'db dyn $crate::bulk_pointee_internals::salsa::Database,
                    owner: $crate::bulk_pointee_internals::BulkOwner<'db>,
                ) -> &'db [Self] {
                    query(db, owner)
                }
            }

            impl<'db> $crate::bulk_pointee_internals::BulkPointee<'db> for $ty {}
        };
    )*};
}
