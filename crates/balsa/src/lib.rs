//! Balsa: **B**atched object allocations for S**alsa**.

use bumpalo::Bump;
use clay_core::FastHashMap;
use derive_where::derive_where;
use salsa::{
    Database, DatabaseKeyIndex, SalsaValue,
    plumbing::{Zalsa, ZalsaDatabase, ZalsaLocal},
};
use std::{
    any::TypeId,
    cell::{Cell, RefCell, UnsafeCell},
    fmt,
    marker::PhantomData,
    mem::{self, DropGuard, MaybeUninit},
    num::NonZeroU64,
    ops::Deref,
    panic::Location,
    ptr::{self, NonNull},
    rc::Rc,
    slice,
    sync::atomic::{
        AtomicU32,
        Ordering::{Acquire, Relaxed, Release},
    },
    thread::LocalKey,
};

// === SalsaValueType === //

pub unsafe trait SalsaValueType: Sized + Copy + Default + 'static {
    type WithLt<'db>: 'db;

    fn adjust_lt<'src, 'dst>(self, orig: Self::WithLt<'src>) -> Self::WithLt<'dst> {
        unsafe {
            // Safety: guaranteed by safety requirements of `SalsaValueType`, which is derived
            // from the requirements of `SalsaValue`.
            mem::transmute(orig)
        }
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

// === Session === //

thread_local! {
    static SESSION_TLS: Cell<Option<NonNull<Session>>> = const { Cell::new(None) };
}

pub struct Session {
    db: NonNull<dyn Database>,
    query_key: Option<DatabaseKeyIndex>,
    cache_tag: NonZeroU64,
    builders: RefCell<FastHashMap<salsa::Id, Rc<BuilderInner>>>,
    pending_late_init: RefCell<FastHashMap<u32, &'static Location<'static>>>,
}

impl fmt::Debug for Session {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Session").finish_non_exhaustive()
    }
}

impl Session {
    pub fn acquire<'db, R>(
        db: &'db dyn Database,
        ret_ty: R,
        f: impl for<'s> FnOnce(&'s Session) -> R::WithLt<'s>,
    ) -> R::WithLt<'db>
    where
        R: SalsaValueType,
    {
        let session = Session {
            db: NonNull::from(db),
            query_key: db.active_query_key(),
            cache_tag: Self::next_tls_cache_tag(),
            builders: RefCell::new(FastHashMap::default()),
            pending_late_init: RefCell::new(FastHashMap::default()),
        };

        let _guard = DropGuard::new(SESSION_TLS.replace(Some(NonNull::from(&session))), |old| {
            SESSION_TLS.set(old);
        });

        ret_ty.adjust_lt(f(&session))
    }

    pub fn with_opt_attached<R>(f: impl FnOnce(Option<&Session>) -> R) -> R {
        let session = SESSION_TLS
            .get()
            .map(|session| unsafe { session.as_ref() })
            .filter(|session| session.query_key == session.db().active_query_key());

        f(session)
    }

    pub fn with_attached<R>(f: impl FnOnce(&Session) -> R) -> R {
        Self::with_opt_attached(|db| f(db.expect("no session bound")))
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
        for builder in self.builders.borrow().values() {
            for entry in builder.entries.borrow().values() {
                unsafe { (entry.specify_fn)(self.db(), builder.owner, &entry.values) };
            }
        }

        let pending_late_init = self.pending_late_init.borrow();

        if !pending_late_init.is_empty() {
            panic!(
                "Some `LateInit`s created during this session have not been initialized: {}",
                pending_late_init
                    .values()
                    .map(|v| v.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
}

// === Obj === //

#[salsa::tracked(debug)]
pub struct ObjOwner<'db> {
    #[returns(copy)]
    namespace: u64,

    #[tracked]
    #[returns(deref)]
    pub friendly_name: String,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct ObjSlot(u32);

impl ObjSlot {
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
        ObjSlot(idx)
    }

    pub const fn as_u32(self) -> u32 {
        self.0
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive_where(Copy, Clone, Hash, Eq, PartialEq)]
pub struct Obj<'db, T> {
    // Make `T` covariant.
    _ty: PhantomData<fn(T)>,
    owner: ObjOwner<'db>,
    slot: ObjSlot,
}

unsafe impl<T> SalsaValue for Obj<'_, T> {}

impl<T> fmt::Debug for Obj<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        salsa::with_attached_database(|db| {
            write!(
                f,
                "({:?} - {:?}).{}",
                self.owner.0,
                self.owner.friendly_name(db),
                self.slot.index(),
            )
        })
        .unwrap_or_else(|| {
            f.debug_struct("Obj")
                .field("owner", &self.owner)
                .field("slot", &self.slot)
                .finish()
        })
    }
}

impl<'db, T> Obj<'db, T> {
    pub fn new(builder: &ObjBuilder<'db>, value: T) -> Self
    where
        T: ObjPointee<'db>,
    {
        builder.alloc(value)
    }

    pub const fn from_parts(owner: ObjOwner<'db>, slot: ObjSlot) -> Self {
        Self {
            _ty: PhantomData,
            owner,
            slot,
        }
    }

    pub const fn owner(self) -> ObjOwner<'db> {
        self.owner
    }

    pub const fn slot(self) -> ObjSlot {
        self.slot
    }

    pub fn r(self, db: &'db Session) -> &'db T
    where
        T: ObjPointee<'db>,
    {
        #[cold]
        #[inline(never)]
        fn slow_fetch<'db, T: ObjPointee<'db>>(db: &'db Session, ptr: Obj<'db, T>) -> &'db T {
            // Attempt to resolve the pointer locally.
            if let Some(builder) = db.builders.borrow_mut().get(&ptr.owner.0) {
                let ptr = builder.entries.borrow()[&T::KEY].values[ptr.slot.index()].cast::<T>();

                return unsafe { &*ptr };
            }

            // Otherwise, resolve it using a query.
            let resolved = T::resolve(db.db(), ptr.owner());

            T::TLS_CACHE.with(|cache| {
                cache.value.set(obj_pointee_pip::ObjTlsCacheInner {
                    tag: Some(db.cache_tag),
                    owner: Some(ptr.owner.0),
                    slice_base: resolved.as_ptr().cast(),
                    slice_len: resolved.len(),
                })
            });

            &resolved[ptr.slot.index()]
        }

        let entry = T::TLS_CACHE.with(|cache| cache.value.get());

        if entry.tag != Some(db.cache_tag) || entry.owner != Some(self.owner.0) {
            return slow_fetch(db, self);
        }

        let slice = unsafe { slice::from_raw_parts(entry.slice_base.cast::<T>(), entry.slice_len) };

        &slice[self.slot.index()]
    }
}

// === Builder === //

pub struct ObjBuilder<'db> {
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

impl fmt::Debug for ObjBuilder<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ObjBuilder").finish_non_exhaustive()
    }
}

impl<'db> ObjBuilder<'db> {
    pub fn new(db: &'db Session, friendly_name: impl fmt::Display, namespace: u64) -> Self {
        let owner = ObjOwner::new(db, namespace, friendly_name.to_string());

        let inner = Rc::new(BuilderInner {
            owner: owner.0,
            tmp_bump: Bump::new(),
            entries: RefCell::new(FastHashMap::default()),
        });

        db.builders.borrow_mut().insert(owner.0, inner.clone());

        Self { db, inner }
    }

    pub fn db(&self) -> &'db Session {
        self.db
    }

    pub fn owner(&self) -> ObjOwner<'db> {
        ObjOwner(self.inner.owner, PhantomData)
    }

    pub fn alloc<T>(&self, value: T) -> Obj<'db, T>
    where
        T: ObjPointee<'db>,
    {
        unsafe fn specify_fn<'db, T: ObjPointee<'db>>(
            db: *const dyn Database,
            owner: salsa::Id,
            values: &[*const ()],
        ) {
            let db = unsafe { &*db };

            let values = values
                .iter()
                .map(|&value| unsafe {
                    // Safety: the session must have expired by this point, making all borrows through
                    // it using this `ObjBuilder` invalid.
                    value.cast::<T>().read()
                })
                .collect::<Vec<_>>();

            T::specify(db, ObjOwner(owner, PhantomData), values);
        }

        let value = self.inner.tmp_bump.alloc(value) as *const T;

        let mut entries = self.inner.entries.borrow_mut();

        let entry = entries.entry(T::KEY).or_insert_with(|| BuilderEntry {
            specify_fn: specify_fn::<T>,
            values: Vec::new(),
        });

        let slot = ObjSlot::new_usize(entry.values.len()).expect("too many slots");
        entry.values.push(value.cast::<()>());

        Obj {
            _ty: PhantomData,
            owner: self.owner(),
            slot,
        }
    }
}

// === Pointee === //

mod obj_pointee_pip {
    use super::*;

    pub struct ObjTlsCache {
        pub(super) value: Cell<ObjTlsCacheInner>,
    }

    #[derive(Copy, Clone)]
    pub(super) struct ObjTlsCacheInner {
        pub(super) tag: Option<NonZeroU64>,
        pub(super) owner: Option<salsa::Id>,
        pub(super) slice_base: *const (),
        pub(super) slice_len: usize,
    }

    pub unsafe trait ObjPointeeInternal<'db>: 'db + Sized + Send + Sync {
        const KEY: TypeId;
        const TLS_CACHE: LocalKey<ObjTlsCache>;

        fn specify(db: &'db dyn Database, owner: ObjOwner<'db>, values: Vec<Self>);

        fn resolve(db: &'db dyn Database, owner: ObjOwner<'db>) -> &'db [Self];
    }
}

impl obj_pointee_pip::ObjTlsCache {
    pub const fn new() -> Self {
        Self {
            value: Cell::new(obj_pointee_pip::ObjTlsCacheInner {
                tag: None,
                owner: None,
                slice_base: ptr::null(),
                slice_len: 0,
            }),
        }
    }
}

pub trait ObjPointee<'db>:
    'db + Sized + Send + Sync + obj_pointee_pip::ObjPointeeInternal<'db>
{
    fn alloc_obj(self, builder: &ObjBuilder<'db>) -> Obj<'db, Self> {
        builder.alloc(self)
    }
}

#[doc(hidden)]
pub mod obj_pointee_internals {
    // Caelum, why must you curse me with such terrible import formatting rules?
    #[rustfmt::skip]
    pub use {
        crate::{
            ObjOwner,
            ObjPointee,
            obj_pointee_pip::{ObjPointeeInternal, ObjTlsCache},
        },
        salsa,
        std::{
            thread_local,
            panic,
            any::TypeId,
            thread::LocalKey,
            vec::Vec,
        },
    };
}

#[macro_export]
macro_rules! obj_pointee {
    ($($ty:ty $(=> [$($attr:tt)*])?),* $(,)?) => {$(
        const _: () = {
            #[$crate::obj_pointee_internals::salsa::tracked(
                specify,
                returns(deref),
                self_ty = $ty,
                $($($attr)*)?
            )]
            fn query<'db>(
                db: &'db dyn $crate::obj_pointee_internals::salsa::Database,
                owner: $crate::obj_pointee_internals::ObjOwner<'db>,
            ) -> $crate::obj_pointee_internals::Vec<$ty> {
                _ = (db, owner);
                $crate::obj_pointee_internals::panic!("owner has not yet been published");
            }

            unsafe impl<'db> $crate::obj_pointee_internals::ObjPointeeInternal<'db> for $ty {
                const KEY: $crate::obj_pointee_internals::TypeId = {
                    struct Anon;

                    $crate::obj_pointee_internals::TypeId::of::<Anon>()
                };

                const TLS_CACHE: $crate::obj_pointee_internals::LocalKey<
                    $crate::obj_pointee_internals::ObjTlsCache,
                > = {
                    $crate::obj_pointee_internals::thread_local! {
                        static TLS_CACHE: $crate::obj_pointee_internals::ObjTlsCache = const {
                            $crate::obj_pointee_internals::ObjTlsCache::new()
                        }
                    }

                    TLS_CACHE
                };

                fn specify(
                    db: &'db dyn $crate::obj_pointee_internals::salsa::Database,
                    owner: $crate::obj_pointee_internals::ObjOwner<'db>,
                    values: $crate::obj_pointee_internals::Vec<Self>,
                ) {
                    query::specify(db, owner, values)
                }

                fn resolve(
                    db: &'db dyn $crate::obj_pointee_internals::salsa::Database,
                    owner: $crate::obj_pointee_internals::ObjOwner<'db>,
                ) -> &'db [Self] {
                    query(db, owner)
                }
            }

            impl<'db> $crate::obj_pointee_internals::ObjPointee<'db> for $ty {}
        };
    )*};
}

// === LateInit === //

const INIT_STATUS_DOING_INIT: u32 = 0;
const INIT_STATUS_INIT: u32 = 1;
const INIT_STATUS_UNINIT_NO_TICKET: u32 = 2;

pub struct LateInit<T> {
    init_ticket_or_status: AtomicU32,
    value: UnsafeCell<MaybeUninit<T>>,
}

unsafe impl<T: SalsaValue> SalsaValue for LateInit<T> {}
unsafe impl<T: Send> Send for LateInit<T> {}
unsafe impl<T: Sync> Sync for LateInit<T> {}

impl<T: fmt::Debug> fmt::Debug for LateInit<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(value) = Self::get(self) {
            value.fmt(f)
        } else {
            f.write_str("<uninit>")
        }
    }
}

impl<T> From<T> for LateInit<T> {
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

impl<T> LateInit<T> {
    pub const fn new(value: T) -> Self {
        Self {
            init_ticket_or_status: AtomicU32::new(INIT_STATUS_INIT),
            value: UnsafeCell::new(MaybeUninit::new(value)),
        }
    }

    pub const fn uninit_untracked() -> Self {
        Self {
            init_ticket_or_status: AtomicU32::new(INIT_STATUS_UNINIT_NO_TICKET),
            value: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    #[track_caller]
    pub fn uninit(db: &Session) -> Self {
        fn gen_init_ticket() -> u32 {
            const BATCH_SIZE: u32 = 4096;

            const {
                assert!(BATCH_SIZE.wrapping_mul((u32::MAX / BATCH_SIZE) + 1) == 0);
            }

            static GLOBAL_GEN: AtomicU32 = AtomicU32::new(0);

            thread_local! {
                static LOCAL_GEN: Cell<(u32, u32)> = const { Cell::new((0, 0)) };
            }

            let (mut curr, mut max) = LOCAL_GEN.get();

            if curr == max {
                curr = GLOBAL_GEN.fetch_add(BATCH_SIZE, Relaxed);
                max = curr + BATCH_SIZE;

                if curr < INIT_STATUS_UNINIT_NO_TICKET {
                    curr = INIT_STATUS_UNINIT_NO_TICKET + 1;
                }
            }

            let id = curr;
            curr += 1;

            LOCAL_GEN.set((curr, max));

            id
        }

        let init_ticket = gen_init_ticket();
        debug_assert!(init_ticket > INIT_STATUS_UNINIT_NO_TICKET);

        db.pending_late_init
            .borrow_mut()
            .insert(init_ticket, Location::caller());

        Self {
            init_ticket_or_status: AtomicU32::new(init_ticket),
            value: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    #[track_caller]
    pub fn init(me: &Self, db: &Session, value: T) {
        let init_ticket_or_status = me.init_ticket_or_status.load(Relaxed);

        match init_ticket_or_status {
            INIT_STATUS_DOING_INIT | INIT_STATUS_INIT => {
                panic!("already initialized");
            }
            INIT_STATUS_UNINIT_NO_TICKET | _ => {
                // (we're properly uninit)
            }
        }

        if me
            .init_ticket_or_status
            .compare_exchange(
                init_ticket_or_status,
                INIT_STATUS_DOING_INIT,
                Relaxed,
                Relaxed,
            )
            .is_err()
        {
            // (probably a race with another initializer)
            panic!("already initialized");
        }

        unsafe { me.value.as_mut_unchecked() }.write(value);

        me.init_ticket_or_status.store(INIT_STATUS_INIT, Release);

        match init_ticket_or_status {
            INIT_STATUS_DOING_INIT | INIT_STATUS_INIT => unreachable!(),
            INIT_STATUS_UNINIT_NO_TICKET => {
                // (nothing to do)
            }
            ticket => {
                db.pending_late_init.borrow_mut().remove(&ticket);
            }
        }
    }

    pub fn is_init(me: &Self) -> bool {
        me.init_ticket_or_status.load(Relaxed) == INIT_STATUS_INIT
    }

    pub fn get(me: &Self) -> Option<&T> {
        let status = me.init_ticket_or_status.load(Acquire);

        if status == INIT_STATUS_INIT {
            Some(unsafe { me.value.as_ref_unchecked().assume_init_ref() })
        } else {
            None
        }
    }
}

impl<T> Deref for LateInit<T> {
    type Target = T;

    #[track_caller]
    fn deref(&self) -> &Self::Target {
        Self::get(self).expect("not initialized")
    }
}

// === Tests === //

#[cfg(test)]
mod tests {
    use super::*;
    use salsa::DatabaseImpl;

    #[test]
    fn session_attach() {
        let db = DatabaseImpl::new();

        Session::with_opt_attached(|v| assert!(v.is_none()));

        Session::acquire(&db, salsa_value_type!(()), |db| {
            Session::with_opt_attached(|v| assert!(v.is_some()));

            #[salsa::tracked]
            fn meow(db: &dyn Database) {
                Session::with_opt_attached(|v| assert!(v.is_none()));

                Session::acquire(db, salsa_value_type!(()), |_db| {
                    Session::with_opt_attached(|v| assert!(v.is_some()));
                });

                Session::with_opt_attached(|v| assert!(v.is_none()));
            }

            meow(db);

            Session::with_opt_attached(|v| assert!(v.is_some()));
        });
    }
}
