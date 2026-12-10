use crate::{ObjBuilder, ObjPointee, Session, pointee::ObjTlsCacheInner};
use derive_where::derive_where;
use salsa::SalsaValue;
use std::{fmt, marker::PhantomData, mem, slice};

#[salsa::tracked(debug)]
pub struct ObjOwner<'db> {
    #[returns(copy)]
    namespace: u64,

    #[tracked]
    #[returns(deref)]
    pub friendly_name: String,
}

impl<'db> ObjOwner<'db> {
    pub const fn from_raw_id(id: salsa::Id) -> Self {
        Self(id, PhantomData)
    }

    pub const fn raw_id(self) -> salsa::Id {
        self.0
    }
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
                cache.value.set(ObjTlsCacheInner {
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
