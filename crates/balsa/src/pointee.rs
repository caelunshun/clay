use crate::{KeyedObj, Obj, ObjBuilder, ObjList, ObjOwner, ObjPtrList, Session};
use salsa::Database;
use std::{any::TypeId, cell::Cell, num::NonZeroU64, ptr, slice, thread::LocalKey};

pub struct ObjTlsCache {
    value: Cell<ObjTlsCacheInner>,
}

#[derive(Copy, Clone)]
struct ObjTlsCacheInner {
    tag: Option<NonZeroU64>,
    owner: Option<salsa::Id>,
    slice_base: *const (),
    slice_len: usize,
}

impl ObjTlsCache {
    pub const fn new() -> Self {
        Self {
            value: Cell::new(ObjTlsCacheInner {
                tag: None,
                owner: None,
                slice_base: ptr::null(),
                slice_len: 0,
            }),
        }
    }
}

pub trait ObjPointee<'db>: 'db + Sized + Send + Sync {
    type ValueKey: ObjKey<'db, Value = Self>;
    type ListKey: ObjKey<'db, Value = Box<[Self]>>;
    type PtrListKey: ObjKey<'db, Value = Box<[Obj<'db, Self>]>>;

    fn alloc_obj(self, builder: &ObjBuilder<'db>) -> Obj<'db, Self> {
        builder.alloc(self)
    }

    fn alloc_iter(
        builder: &ObjBuilder<'db>,
        iter: impl IntoIterator<Item = Self>,
    ) -> ObjList<'db, Self> {
        ObjList::new_iter(builder, iter)
    }

    fn alloc_ptr_iter(
        builder: &ObjBuilder<'db>,
        iter: impl IntoIterator<Item = Obj<'db, Self>>,
    ) -> ObjPtrList<'db, Self> {
        ObjPtrList::new_iter(builder, iter)
    }
}

pub trait ObjKey<'db>: 'static + Sized + ObjKeyInternal<'db, Value_ = Self::Value> {
    type Value: 'db + Sized + Send + Sync;

    fn lookup(db: &'db Session, obj: KeyedObj<'db, Self::Value, Self>) -> &'db Self::Value {
        #[cold]
        #[inline(never)]
        fn slow_fetch<'db, K>(db: &'db Session, ptr: KeyedObj<'db, K::Value, K>) -> &'db K::Value
        where
            K: ObjKey<'db>,
        {
            // Attempt to resolve the pointer locally.
            if let Some(builder) = db.builders.borrow_mut().get(&ptr.owner().raw_id()) {
                let ptr =
                    builder.entries.borrow()[&K::KEY].values[ptr.slot().index()].cast::<K::Value>();

                return unsafe { &*ptr };
            }

            // Otherwise, resolve it using a query.
            let resolved = K::resolve(db.db(), ptr.owner());

            K::TLS_CACHE.with(|cache| {
                cache.value.set(ObjTlsCacheInner {
                    tag: Some(db.cache_tag),
                    owner: Some(ptr.owner().raw_id()),
                    slice_base: resolved.as_ptr().cast(),
                    slice_len: resolved.len(),
                })
            });

            &resolved[ptr.slot().index()]
        }

        let entry = Self::TLS_CACHE.with(|cache| cache.value.get());

        if entry.tag != Some(db.cache_tag) || entry.owner != Some(obj.owner().raw_id()) {
            return slow_fetch(db, obj);
        }

        let slice = unsafe {
            slice::from_raw_parts(entry.slice_base.cast::<Self::Value>(), entry.slice_len)
        };

        &slice[obj.slot().index()]
    }
}

pub unsafe trait ObjKeyInternal<'db> {
    type Value_: 'db + Sized + Send + Sync;

    const KEY: TypeId;
    const TLS_CACHE: LocalKey<ObjTlsCache>;

    fn specify(db: &'db dyn Database, owner: ObjOwner<'db>, values: Vec<Self::Value_>);

    fn resolve(db: &'db dyn Database, owner: ObjOwner<'db>) -> &'db [Self::Value_];
}

#[doc(hidden)]
pub mod obj_pointee_internals {

    // Caelum, why must you curse me with such terrible import formatting rules?
    #[rustfmt::skip]
    pub use {
        crate::{
            ObjOwner,
            Obj,
            ObjPointee,
            ObjKey,
            obj_key,
        },
        super::{ObjTlsCache, ObjKeyInternal},
        salsa,
        std::{
            thread_local,
            panic,
            any::TypeId,
            thread::LocalKey,
            vec::Vec,
            boxed::Box,
        },
    };
}

#[macro_export]
macro_rules! obj_key {
    ($(
        $(#[$($attr:tt)*])*
        $vis:vis $key:ident $([$($salsa:tt)*])? = $value:ty;
    )*) => {$(
        $(#[$($attr)*])*
        $vis struct $key(!);

        const _: () = {
            type Value<'db> = $value;

            #[$crate::obj_pointee_internals::salsa::tracked(
                specify,
                returns(deref),
                self_ty = Value<'db>,
                $($($salsa)*)?
            )]
            fn query<'db>(
                db: &'db dyn $crate::obj_pointee_internals::salsa::Database,
                owner: $crate::obj_pointee_internals::ObjOwner<'db>,
            ) -> $crate::obj_pointee_internals::Vec<Value<'db>> {
                _ = (db, owner);
                $crate::obj_pointee_internals::panic!("owner has not yet been published");
            }

            impl<'db> $crate::obj_pointee_internals::ObjKey<'db> for $key {
                type Value = Value<'db>;
            }

            unsafe impl<'db> $crate::obj_pointee_internals::ObjKeyInternal<'db> for $key {
                type Value_ = Value<'db>;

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
                    values: $crate::obj_pointee_internals::Vec<Value<'db>>,
                ) {
                    query::specify(db, owner, values)
                }

                fn resolve(
                    db: &'db dyn $crate::obj_pointee_internals::salsa::Database,
                    owner: $crate::obj_pointee_internals::ObjOwner<'db>,
                ) -> &'db [Value<'db>] {
                    query(db, owner)
                }
            }
        };
    )*};
}

#[macro_export]
macro_rules! obj_pointee {
    ($($ty:ty $(=> [$($salsa:tt)*])?),* $(,)?) => {$(
        const _: () = {
            $crate::obj_pointee_internals::obj_key! {
                pub ValueKey $([$($salsa)*])? = $ty;
                pub ListKey $([$($salsa)*])? = $crate::obj_pointee_internals::Box<[$ty]>;
                pub PtrListKey $([$($salsa)*])? = $crate::obj_pointee_internals::Box<[
                    $crate::obj_pointee_internals::Obj<'db, $ty>
                ]>;
            }

            impl<'db> $crate::obj_pointee_internals::ObjPointee<'db> for $ty {
                type ValueKey = ValueKey;
                type ListKey = ListKey;
                type PtrListKey = PtrListKey;
            }
        };
    )*};
}
