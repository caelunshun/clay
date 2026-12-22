use crate::{KeyedObj, Obj, ObjBuilder, ObjList, ObjOwner, ObjPtrList, Session};
use salsa::{AsId, Database};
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
    #[expect(clippy::new_without_default)] // only used in macro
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

pub trait ObjPointee: 'static + Sized + Send + Sync {
    type ValueKey: ObjKey<Value = Self>;
    type ListKey: ObjKey<Value = Box<[Self]>>;
    type PtrListKey: ObjKey<Value = Box<[Obj<Self>]>>;

    fn alloc_obj(self, builder: &ObjBuilder<'_>) -> Obj<Self> {
        builder.alloc(self)
    }

    fn alloc_iter(builder: &ObjBuilder<'_>, iter: impl IntoIterator<Item = Self>) -> ObjList<Self> {
        ObjList::new_iter(builder, iter)
    }

    fn alloc_ptr_iter(
        builder: &ObjBuilder<'_>,
        iter: impl IntoIterator<Item = Obj<Self>>,
    ) -> ObjPtrList<Self> {
        ObjPtrList::new_iter(builder, iter)
    }
}

pub trait ObjKey: 'static + Sized + ObjKeyInternal<Value_ = Self::Value> {
    type Value: 'static + Sized + Send + Sync;

    fn lookup(s: &Session, obj: KeyedObj<Self::Value, Self>) -> &Self::Value {
        #[cold]
        #[inline(never)]
        fn slow_fetch<K: ObjKey>(s: &Session, ptr: KeyedObj<K::Value, K>) -> &K::Value {
            // Attempt to resolve the pointer locally.
            if let Some(builder) = s.builders.borrow_mut().get(&ptr.owner().as_id()) {
                let ptr =
                    builder.entries.borrow()[&K::KEY].values[ptr.slot().index()].cast::<K::Value>();

                return unsafe { &*ptr };
            }

            // Otherwise, resolve it using a query.
            let resolved = K::resolve(s.db(), ptr.owner());

            K::TLS_CACHE.with(|cache| {
                cache.value.set(ObjTlsCacheInner {
                    tag: Some(s.session_uid),
                    owner: Some(ptr.owner().as_id()),
                    slice_base: resolved.as_ptr().cast(),
                    slice_len: resolved.len(),
                })
            });

            &resolved[ptr.slot().index()]
        }

        let entry = Self::TLS_CACHE.with(|cache| cache.value.get());

        if entry.tag != Some(s.session_uid) || entry.owner != Some(obj.owner().as_id()) {
            return slow_fetch(s, obj);
        }

        let slice = unsafe {
            slice::from_raw_parts(entry.slice_base.cast::<Self::Value>(), entry.slice_len)
        };

        &slice[obj.slot().index()]
    }
}

pub unsafe trait ObjKeyInternal {
    type Value_: 'static + Sized + Send + Sync;

    const KEY: TypeId;
    const TLS_CACHE: LocalKey<ObjTlsCache>;

    fn specify(db: &dyn Database, owner: ObjOwner, values: Vec<Self::Value_>);

    fn resolve(db: &dyn Database, owner: ObjOwner) -> &[Self::Value_];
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
            #[$crate::obj_pointee_internals::salsa::tracked(
                specify,
                returns(deref),
                self_ty = $value,
                $($($salsa)*)?
            )]
            fn query(
                db: &dyn $crate::obj_pointee_internals::salsa::Database,
                owner: $crate::obj_pointee_internals::ObjOwner,
            ) -> $crate::obj_pointee_internals::Vec<$value> {
                _ = (db, owner);
                $crate::obj_pointee_internals::panic!("owner has not yet been published");
            }

            impl $crate::obj_pointee_internals::ObjKey for $key {
                type Value = $value;
            }

            unsafe impl $crate::obj_pointee_internals::ObjKeyInternal for $key {
                type Value_ = $value;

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
                    db: &dyn $crate::obj_pointee_internals::salsa::Database,
                    owner: $crate::obj_pointee_internals::ObjOwner,
                    values: $crate::obj_pointee_internals::Vec<$value>,
                ) {
                    query::specify(db, owner, values)
                }

                fn resolve(
                    db: &dyn $crate::obj_pointee_internals::salsa::Database,
                    owner: $crate::obj_pointee_internals::ObjOwner,
                ) -> &[$value] {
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
                    $crate::obj_pointee_internals::Obj<$ty>
                ]>;
            }

            impl $crate::obj_pointee_internals::ObjPointee for $ty {
                type ValueKey = ValueKey;
                type ListKey = ListKey;
                type PtrListKey = PtrListKey;
            }
        };
    )*};
}
