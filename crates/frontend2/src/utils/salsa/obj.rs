//! A more automatic form of the Salsa pattern of writing...
//!
//! ```ignore
//! #[salsa::tracked]
//! pub struct FuncId<'db> { }
//!
//! #[salsa::tracked]
//! pub struct Func<'db> {
//!     id: FuncId<'db>,
//!     #[tracked]
//!     body: FuncBody<'db>,
//! }
//!
//! #[derive(Hash, Eq, PartialEq, SalsaValue)]
//! struct FuncBody<'db> {
//!     exprs: IndexVec<ExprId, Expr>,
//!     stmts: IndexVec<StmtId, Stmt>,
//! }
//!
//! pub struct FuncExpr<'db> {
//!     owner: FuncId<'db>,
//!     expr: ExprId,
//! }
//!
//! pub struct FuncStmt<'db> {
//!     owner: FuncId<'db>,
//!     expr: StmtId,
//! }
//! ```
//!
//! An `ObjOwner` replaces the need for a `FuncBody` struct by providing an interface for allocating
//! collections of many different types of objects simultaneously and fetching them in a
//! Salsa-friendly way. Objects can be referenced by `Obj`s using the `my_obj.r(db)` method. `Obj`s
//! can be properly cyclic without issue.

use clay_core::FastHashMap;
use derive_where::derive_where;
use index_vec::{IndexSlice, IndexVec, define_index_type};
use salsa::{Database, SalsaValue};
use std::{any::TypeId, cell::Cell, hash, marker::PhantomData, mem::DropGuard, ptr::NonNull};

fn assert_same_owner<'db>(expected: ObjOwnerId<'db>, actual: ObjOwnerId<'db>) {
    assert_eq!(expected, actual);
}

// === ObjOwnerId === //

define_index_type! {
    pub struct ObjSlotIdx = u32;
}

#[salsa::tracked(debug)]
pub struct ObjOwnerId<'db> {
    #[returns(copy)]
    pub name: &'static str,

    #[returns(copy)]
    pub untracked: u64,
}

// === ObjOwnerBuilder === //

pub struct ObjOwnerBuilder<'db> {
    db: &'db dyn Database,
    id: ObjOwnerId<'db>,
    collections: FastHashMap<TypeId, Box<dyn 'db + ErasedCollection<'db>>>,
}

trait ErasedCollection<'db> {
    fn specify(self: Box<Self>, db: &'db dyn Database, owner: ObjOwnerId<'db>);
}

impl<'db, T: ObjPointee<'db>> ErasedCollection<'db> for IndexVec<ObjSlotIdx, T> {
    fn specify(self: Box<Self>, db: &'db dyn Database, owner: ObjOwnerId<'db>) {
        T::specify_query(db, owner, *self);
    }
}

impl<'db> ObjOwnerBuilder<'db> {
    pub fn new(db: &'db dyn Database, name: &'static str, untracked: u64) -> Self {
        Self {
            db,
            id: ObjOwnerId::new(db, name, untracked),
            collections: FastHashMap::default(),
        }
    }

    pub fn id(&self) -> ObjOwnerId<'db> {
        self.id
    }

    pub fn alloc<T: ObjPointee<'db>>(&mut self, value: T) -> Obj<'db, T> {
        let slot = self.pointee_slice_mut::<T>().push(value);

        Obj {
            _ty: PhantomData,
            owner: self.id,
            slot,
        }
    }

    pub fn get<T: ObjPointee<'db>>(&self, obj: Obj<'db, T>) -> &T {
        self.pointee_slice::<T>().get(obj)
    }

    pub fn get_mut<T: ObjPointee<'db>>(&mut self, obj: Obj<'db, T>) -> &mut T {
        assert_same_owner(self.id, obj.owner);

        &mut self.pointee_slice_mut::<T>()[obj.slot]
    }

    pub fn pointee_slice<T: ObjPointee<'db>>(&self) -> ObjSlice<'db, T> {
        let Some(slot) = self.collections.get(&T::AS_KEY) else {
            return ObjSlice {
                owner: self.id,
                elems: &IndexSlice::new(&[]),
            };
        };

        let slot = &**slot as *const dyn ErasedCollection<'db> as *const IndexVec<ObjSlotIdx, T>;

        ObjSlice {
            owner: self.id,
            elems: unsafe { &*slot },
        }
    }

    pub fn pointee_slice_mut<T: ObjPointee<'db>>(&mut self) -> &mut IndexVec<ObjSlotIdx, T> {
        let slot = self
            .collections
            .entry(T::AS_KEY)
            .or_insert_with(|| Box::new(IndexVec::<ObjSlotIdx, T>::new()));

        let slot = &mut **slot as *mut dyn ErasedCollection<'db> as *mut IndexVec<ObjSlotIdx, T>;

        unsafe { &mut *slot }
    }

    pub fn finish(self) {
        for collection in self.collections.into_values() {
            collection.specify(self.db, self.id);
        }
    }
}

// === ObjSlice === //

#[derive_where(Copy, Clone)]
pub struct ObjSlice<'db, T> {
    pub owner: ObjOwnerId<'db>,
    pub elems: &'db IndexSlice<ObjSlotIdx, [T]>,
}

impl<'db, T> ObjSlice<'db, T> {
    pub fn lookup(db: &'db dyn Database, owner: ObjOwnerId<'db>) -> Self
    where
        T: ObjPointee<'db>,
    {
        let Some(db_for_cache) = pointee_cache::DbActiveForCache::acquire(db) else {
            return ObjSlice {
                owner,
                elems: T::lookup_query(db, owner),
            };
        };

        T::with_tls_pointee_cache(|cache| {
            let resolved = unsafe {
                // Safety: type match guaranteed by `ObjPointee`'s `unsafe` requirements.
                cache.lookup::<T>(db_for_cache, owner)
            };

            if let Some(resolved) = resolved {
                return resolved;
            }

            let resolved = ObjSlice {
                owner,
                elems: T::lookup_query(db, owner),
            };

            unsafe {
                // Safety: same as above
                cache.put(db_for_cache, resolved);
            }

            resolved
        })
    }

    pub fn get(self, obj: Obj<'db, T>) -> &'db T {
        assert_same_owner(self.owner, obj.owner);

        &self.elems[obj.slot]
    }
}

#[doc(hidden)]
mod pointee_cache {
    use super::*;

    struct GlobalState {
        generation: Cell<u64>,
        db: Cell<Option<NonNull<dyn Database>>>,
    }

    thread_local! {
        static GLOBAL: GlobalState = const {
            GlobalState {
                generation: Cell::new(0),
                db: Cell::new(None),
            }
        };
    }

    pub fn bind_db_for_fast_pointee_cache(db: &dyn Database, f: impl FnOnce()) {
        GLOBAL.with(|global| {
            let _guard = DropGuard::new(global.db.replace(Some(NonNull::from(db))), |replaced| {
                global.db.set(replaced);
            });

            global.generation.update(|v| v + 1);

            f();
        })
    }

    pub fn invalidate_fast_pointee_cache() {
        GLOBAL.with(|global| {
            global.generation.update(|v| v + 1);
        });
    }

    #[derive(Copy, Clone)]
    pub struct DbActiveForCache<'db> {
        _ty: PhantomData<&'db dyn Database>,
        generation: u64,
    }

    impl<'db> DbActiveForCache<'db> {
        pub fn acquire(db: &'db dyn Database) -> Option<Self> {
            GLOBAL.with(|global| {
                if global.db.get() != Some(NonNull::from(db)) {
                    return None;
                }

                Some(Self {
                    _ty: PhantomData,
                    generation: global.generation.get(),
                })
            })
        }
    }

    pub struct FastObjPointeeCache {
        entry: Cell<Option<FastObjPointeeCacheInner>>,
    }

    #[derive(Copy, Clone)]
    struct FastObjPointeeCacheInner {
        generation: u64,
        owner: salsa::Id,
        slice_base: NonNull<()>,
        slice_len: usize,
    }

    impl Default for FastObjPointeeCache {
        fn default() -> Self {
            Self::new()
        }
    }

    impl FastObjPointeeCache {
        pub const fn new() -> Self {
            Self {
                entry: Cell::new(None),
            }
        }

        pub unsafe fn lookup<'db, T>(
            &self,
            db: DbActiveForCache<'db>,
            owner: ObjOwnerId<'db>,
        ) -> Option<ObjSlice<'db, T>> {
            let entry = self.entry.get()?;

            if entry.generation != db.generation {
                return None;
            }

            if entry.owner != owner.0 {
                return None;
            }

            let elems = unsafe {
                // Safety: type safety provided by caller; lifetime guaranteed using guard
                NonNull::slice_from_raw_parts(entry.slice_base.cast::<T>(), entry.slice_len)
                    .as_ref()
            };

            Some(ObjSlice {
                owner,
                elems: IndexSlice::from_slice(elems),
            })
        }

        pub unsafe fn put<'db, T>(&self, db: DbActiveForCache<'db>, slice: ObjSlice<'db, T>) {
            self.entry.set(Some(FastObjPointeeCacheInner {
                generation: db.generation,
                owner: slice.owner.0,
                slice_base: NonNull::<[T]>::from(slice.elems.as_raw_slice()).cast::<()>(),
                slice_len: slice.elems.len(),
            }));
        }
    }
}

pub use self::pointee_cache::{bind_db_for_fast_pointee_cache, invalidate_fast_pointee_cache};
use crate::utils::salsa::obj::obj_pointee_priv::ObjPointeePriv;

// === ObjPointee === //

mod obj_pointee_priv {
    use super::*;

    pub unsafe trait ObjPointeePriv<'db>: Sized {
        #[doc(hidden)]
        const AS_KEY: TypeId;

        #[doc(hidden)]
        fn specify_query(
            db: &'db dyn Database,
            owner: ObjOwnerId<'db>,
            values: IndexVec<ObjSlotIdx, Self>,
        );

        #[doc(hidden)]
        fn lookup_query(
            db: &'db dyn Database,
            owner: ObjOwnerId<'db>,
        ) -> &'db IndexSlice<ObjSlotIdx, [Self]>;

        #[doc(hidden)]
        fn with_tls_pointee_cache<R>(f: impl FnOnce(&pointee_cache::FastObjPointeeCache) -> R)
        -> R;
    }
}

pub trait ObjPointee<'db>:
    'db + Sized + hash::Hash + Eq + SalsaValue + ObjPointeePriv<'db>
{
    fn alloc_obj(self, db: &mut ObjOwnerBuilder<'db>) -> Obj<'db, Self> {
        db.alloc(self)
    }
}

#[doc(hidden)]
pub mod obj_pointee_internals {
    pub use super::{
        ObjOwnerId, ObjPointee, ObjSlotIdx, obj_pointee_priv::ObjPointeePriv,
        pointee_cache::FastObjPointeeCache,
    };
    pub use index_vec::{IndexSlice, IndexVec};
    use salsa::SalsaValue;
    pub use salsa::{Database, tracked};
    pub use std::{any::TypeId, ops::FnOnce, panic, thread_local};

    #[derive(SalsaValue, Hash, Eq, PartialEq)]
    pub struct IndexVecWrapper<T>(
        #[salsa_value(unsafe(prove(T: SalsaValue)))] pub IndexVec<ObjSlotIdx, T>,
    );
}

#[macro_export]
macro_rules! obj_pointee {
    ($($ty:ty),*$(,)?) => {$(
        const _: () = {
            #[$crate::utils::salsa::obj_pointee_internals::tracked(specify)]
            fn obj_query<'db>(
                db: &'db dyn $crate::utils::salsa::obj_pointee_internals::Database,
                owner: $crate::utils::salsa::obj_pointee_internals::ObjOwnerId<'db>,
            ) -> $crate::utils::salsa::obj_pointee_internals::IndexVecWrapper<$ty> {
                _ = (db, owner);
                $crate::utils::salsa::obj_pointee_internals::panic!("never finished");
            }

            impl<'db> $crate::utils::salsa::obj_pointee_internals::ObjPointee<'db> for $ty {}

            unsafe impl<'db> $crate::utils::salsa::obj_pointee_internals::ObjPointeePriv<'db> for $ty {
                const AS_KEY: $crate::utils::salsa::obj_pointee_internals::TypeId = {
                    struct Key;

                    $crate::utils::salsa::obj_pointee_internals::TypeId::of::<Key>()
                };

                fn specify_query(
                    db: &'db dyn $crate::utils::salsa::obj_pointee_internals::Database,
                    owner: $crate::utils::salsa::obj_pointee_internals::ObjOwnerId<'db>,
                    values: $crate::utils::salsa::obj_pointee_internals::IndexVec<
                        $crate::utils::salsa::obj_pointee_internals::ObjSlotIdx,
                        Self,
                    >,
                ) {
                    obj_query::specify(
                        db,
                        owner,
                        $crate::utils::salsa::obj_pointee_internals::IndexVecWrapper(values),
                    );
                }

                fn lookup_query(
                    db: &'db dyn $crate::utils::salsa::obj_pointee_internals::Database,
                    owner: $crate::utils::salsa::obj_pointee_internals::ObjOwnerId<'db>,
                ) -> &'db $crate::utils::salsa::obj_pointee_internals::IndexSlice<
                    $crate::utils::salsa::obj_pointee_internals::ObjSlotIdx,
                    [Self],
                > {
                    &obj_query(db, owner).0
                }

                fn with_tls_pointee_cache<R>(
                    f: impl $crate::utils::salsa::obj_pointee_internals::FnOnce(
                        &$crate::utils::salsa::obj_pointee_internals::FastObjPointeeCache
                    ) -> R,
                ) -> R {
                    $crate::utils::salsa::obj_pointee_internals::thread_local! {
                        static CACHE: $crate::utils::salsa::obj_pointee_internals::FastObjPointeeCache
                            = const { $crate::utils::salsa::obj_pointee_internals::FastObjPointeeCache::new() };
                    }

                    CACHE.with(f)
                }
            }
        };
    )*};
}

pub use obj_pointee;

// === Obj === //

#[derive_where(Copy, Clone, Hash, Eq, PartialEq)]
#[derive(SalsaValue)]
pub struct Obj<'db, T> {
    // Allow `T` to be upcasted.
    _ty: PhantomData<fn() -> T>,
    owner: ObjOwnerId<'db>,
    slot: ObjSlotIdx,
}

impl<'db, T> Obj<'db, T> {
    pub fn new(builder: &mut ObjOwnerBuilder<'db>, value: T) -> Self
    where
        T: ObjPointee<'db>,
    {
        builder.alloc(value)
    }

    pub fn from_parts(owner: ObjOwnerId<'db>, slot: ObjSlotIdx) -> Self {
        Self {
            _ty: PhantomData,
            owner,
            slot,
        }
    }

    pub fn owner(self) -> ObjOwnerId<'db> {
        self.owner
    }

    pub fn slot(self) -> ObjSlotIdx {
        self.slot
    }

    pub fn r<'a>(self, db: impl ReadObj<'a, 'db, T>) -> &'a T {
        db.read_obj(self)
    }

    pub fn m<'a>(self, db: &'a mut ObjOwnerBuilder<'db>) -> &'a mut T
    where
        T: ObjPointee<'db>,
    {
        db.get_mut(self)
    }
}

pub trait ReadObj<'a, 'db, T>: Sized {
    fn read_obj(self, obj: Obj<'db, T>) -> &'a T;
}

impl<'db, T> ReadObj<'db, 'db, T> for ObjSlice<'db, T> {
    fn read_obj(self, obj: Obj<'db, T>) -> &'db T {
        &self.get(obj)
    }
}

impl<'a, 'db, T: ObjPointee<'db>> ReadObj<'a, 'db, T> for &'a ObjOwnerBuilder<'db> {
    fn read_obj(self, obj: Obj<'db, T>) -> &'a T {
        self.get(obj)
    }
}

impl<'db, T: ObjPointee<'db>> ReadObj<'db, 'db, T> for &'db dyn Database {
    fn read_obj(self, obj: Obj<'db, T>) -> &'db T {
        &ObjSlice::<'db, T>::lookup(self, obj.owner()).elems[obj.slot()]
    }
}

mod demo {
    use crate::utils::salsa::{ObjOwnerBuilder, ObjPointee as _};
    use salsa::{Database, SalsaValue};
    use std::marker::PhantomData;

    #[derive(Hash, Eq, PartialEq, SalsaValue)]
    pub struct Meow<'db> {
        foo: PhantomData<&'db ()>,
    }

    obj_pointee!(Meow<'db>);

    #[derive(Hash, Eq, PartialEq, SalsaValue)]
    pub struct Mew {
        foo: u32,
    }

    obj_pointee!(Mew);

    fn meow(db: &dyn Database) {
        let mut arena = ObjOwnerBuilder::new(db, "meow", 0);

        let mew = Mew { foo: 0 }.alloc_obj(&mut arena);

        mew.m(&mut arena).foo += 1;

        mew.r(&arena).foo;
    }
}
