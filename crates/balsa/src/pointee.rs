use crate::{Obj, ObjBuilder, ObjOwner};
use salsa::Database;
use std::{any::TypeId, cell::Cell, num::NonZeroU64, ptr, thread::LocalKey};

pub struct ObjTlsCache {
    pub(crate) value: Cell<ObjTlsCacheInner>,
}

#[derive(Copy, Clone)]
pub(crate) struct ObjTlsCacheInner {
    pub(crate) tag: Option<NonZeroU64>,
    pub(crate) owner: Option<salsa::Id>,
    pub(crate) slice_base: *const (),
    pub(crate) slice_len: usize,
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

pub unsafe trait ObjPointeeInternal<'db>: 'db + Sized + Send + Sync {
    const KEY: TypeId;
    const TLS_CACHE: LocalKey<ObjTlsCache>;

    fn specify(db: &'db dyn Database, owner: ObjOwner<'db>, values: Vec<Self>);

    fn resolve(db: &'db dyn Database, owner: ObjOwner<'db>) -> &'db [Self];
}

pub trait ObjPointee<'db>: 'db + Sized + Send + Sync + ObjPointeeInternal<'db> {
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
        },
        super::{ObjPointeeInternal, ObjTlsCache},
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
