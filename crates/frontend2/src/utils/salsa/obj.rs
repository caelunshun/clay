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

use clay_core::{FastHashMap, FixedFastHashBuilder};
use core::fmt;
use derive_where::derive_where;
use index_vec::{IndexSlice, IndexVec, define_index_type};
use salsa::{Database, SalsaValue};
use std::{
    any::{Any, TypeId},
    cell::Cell,
    hash::{self, BuildHasher as _, Hasher as _},
    marker::PhantomData,
    ptr::NonNull,
};

// === ObjOwnerId === //

define_index_type! {
    pub struct ObjSlotIdx = u32;
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct ObjOwnerId<'db>(ObjOwnerIdInner<'db>);

#[salsa::tracked]
struct ObjOwnerIdInner<'db> {
    ns: ErasedNamespace<'db>,
}

impl fmt::Debug for ObjOwnerId<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("ObjOwnerId").field(&self.salsa_id()).finish()
    }
}

impl<'db> ObjOwnerId<'db> {
    pub fn from_salsa_id(id: salsa::Id) -> Self {
        Self(ObjOwnerIdInner(id, PhantomData))
    }

    pub fn salsa_id(self) -> salsa::Id {
        self.0.0
    }
}

#[derive(SalsaValue)]
struct ErasedNamespace<'db>(Box<dyn 'db + ErasedNamespaceInner>);

impl hash::Hash for ErasedNamespace<'_> {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash_erased());
    }
}

impl Eq for ErasedNamespace<'_> {}

impl PartialEq for ErasedNamespace<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0.eq_erased(&*other.0)
    }
}

trait ErasedNamespaceInner: SalsaValue + Send + Sync {
    fn hash_erased(&self) -> u64;

    fn eq_erased(&self, other: &dyn ErasedNamespaceInner) -> bool;
}

impl<T> ErasedNamespaceInner for T
where
    T: SalsaValue + Send + Sync + hash::Hash + Eq,
{
    fn hash_erased(&self) -> u64 {
        let mut hasher = FixedFastHashBuilder::with_seed(0).build_hasher();
        self.hash(&mut hasher);
        hasher.finish()
    }

    fn eq_erased(&self, other: &dyn ErasedNamespaceInner) -> bool {
        todo!()
    }
}

// === ObjOwnerBuilder === //

pub struct ObjOwnerBuilder<'db> {
    db: &'db dyn Database,
    id: ObjOwnerId<'db>,
    collections: FastHashMap<TypeId, Box<dyn Any>>,
}

impl<'db> ObjOwnerBuilder<'db> {
    pub fn new(db: &'db dyn Database) -> Self {
        todo!()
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
            return T::lookup_query(db, owner);
        };

        T::with_tls_pointee_cache(|cache| {
            let resolved = unsafe {
                // Safety: type match guaranteed by `ObjPointee`'s `unsafe` requirements.
                cache.lookup::<T>(db_for_cache, owner)
            };

            if let Some(resolved) = resolved {
                return resolved;
            }

            let resolved = T::lookup_query(db, owner);

            unsafe {
                // Safety: same as above
                cache.put(db_for_cache, resolved);
            }

            resolved
        })
    }
}

#[doc(hidden)]
mod pointee_cache {
    use super::*;
    use std::mem::DropGuard;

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

            if entry.owner != owner.salsa_id() {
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
                owner: slice.owner.salsa_id(),
                slice_base: NonNull::<[T]>::from(slice.elems.as_raw_slice()).cast::<()>(),
                slice_len: slice.elems.len(),
            }));
        }
    }
}

pub use self::pointee_cache::{bind_db_for_fast_pointee_cache, invalidate_fast_pointee_cache};

// === ObjPointee === //

pub unsafe trait ObjPointee<'db>: Sized + hash::Hash + Eq + SalsaValue {
    const AS_KEY: TypeId;

    fn specify_query(
        db: &'db dyn Database,
        owner: ObjOwnerId<'db>,
        values: IndexVec<ObjSlotIdx, Self>,
    );

    fn lookup_query(db: &'db dyn Database, owner: ObjOwnerId<'db>) -> ObjSlice<'db, Self>;

    fn with_tls_pointee_cache<R>(f: impl FnOnce(&pointee_cache::FastObjPointeeCache) -> R) -> R;
}

#[macro_export]
macro_rules! obj_pointee {
    ($($ty:ty),*$(,)?) => {$(
        // TODO
    )*};
}

pub use obj_pointee;

// === Obj === //

#[derive_where(Copy, Clone, Hash, Eq, PartialEq)]
#[derive(SalsaValue)]
pub struct Obj<'db, T: ObjPointee<'db>> {
    // Allow `T` to be upcasted.
    _ty: PhantomData<fn() -> T>,
    owner: ObjOwnerId<'db>,
    slot: ObjSlotIdx,
}

impl<'db, T: ObjPointee<'db>> Obj<'db, T> {
    pub fn new(builder: &mut ObjOwnerBuilder<'db>, value: T) -> Self {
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

    pub fn r(self, db: impl ReadObj<'db, T>) -> &'db T {
        db.read_obj(self)
    }
}

pub trait ReadObj<'db, T: ObjPointee<'db>>: Sized {
    fn read_obj(self, obj: Obj<'db, T>) -> &'db T;
}

impl<'db, T: ObjPointee<'db>> ReadObj<'db, T> for ObjSlice<'db, T> {
    fn read_obj(self, obj: Obj<'db, T>) -> &'db T {
        assert_eq!(self.owner, obj.owner());
        &self.elems[obj.slot()]
    }
}

impl<'db, T: ObjPointee<'db>> ReadObj<'db, T> for &'db dyn Database {
    fn read_obj(self, obj: Obj<'db, T>) -> &'db T {
        &ObjSlice::<'db, T>::lookup(self, obj.owner()).elems[obj.slot()]
    }
}
