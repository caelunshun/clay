use crate::{ObjBuilder, ObjKey, ObjPointee, Session};
use derive_where::derive_where;
use salsa::SalsaValue;
use std::{fmt, marker::PhantomData, mem};

#[salsa::tracked(debug, no_lifetime)]
pub struct ObjOwner {
    #[returns(copy)]
    namespace: u64,

    #[tracked]
    #[returns(deref)]
    pub friendly_name: String,
}

impl ObjOwner {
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

pub type Obj<T> = KeyedObj<T, <T as ObjPointee>::ValueKey>;
pub type ObjList<T> = KeyedObj<Box<[T]>, <T as ObjPointee>::ListKey>;
pub type ObjPtrList<T> = KeyedObj<Box<[Obj<T>]>, <T as ObjPointee>::PtrListKey>;

#[derive_where(Copy, Clone, Hash, Eq, PartialEq)]
pub struct KeyedObj<T, K> {
    // Make `T` covariant.
    _ty: PhantomData<fn() -> (T, K)>,
    owner: ObjOwner,
    slot: ObjSlot,
}

unsafe impl<T, K> SalsaValue for KeyedObj<T, K> {}

impl<T, K> fmt::Debug for KeyedObj<T, K> {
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

impl<T, K> KeyedObj<T, K> {
    pub fn new(builder: &ObjBuilder<'_>, value: T) -> Self
    where
        K: ObjKey<Value = T>,
    {
        builder.alloc(value)
    }

    pub fn new_iter<I>(builder: &ObjBuilder<'_>, iter: impl IntoIterator<Item = I>) -> Self
    where
        K: ObjKey<Value = T>,
        T: FromIterator<I>,
    {
        Self::new(builder, iter.into_iter().collect())
    }

    pub fn r<'db>(self, s: &'db Session) -> &'db T
    where
        K: ObjKey<Value = T>,
    {
        K::lookup(s, self)
    }

    pub const fn from_parts(owner: ObjOwner, slot: ObjSlot) -> Self {
        Self {
            _ty: PhantomData,
            owner,
            slot,
        }
    }

    pub const fn owner(self) -> ObjOwner {
        self.owner
    }

    pub const fn slot(self) -> ObjSlot {
        self.slot
    }
}

pub trait ObjIterExt: Sized + IntoIterator {
    fn alloc_objs_keyed<C, K>(self, builder: &ObjBuilder<'_>) -> KeyedObj<C, K>
    where
        C: FromIterator<Self::Item>,
        K: ObjKey<Value = C>,
    {
        KeyedObj::new_iter(builder, self)
    }

    fn alloc_objs(self, builder: &ObjBuilder<'_>) -> ObjList<Self::Item>
    where
        Self::Item: ObjPointee,
    {
        ObjList::new_iter(builder, self)
    }
}

pub trait ObjPtrIterExt: Sized + IntoIterator<Item = Obj<Self::Value>> {
    type Value: ObjPointee;

    fn alloc_ptr_objs(self, builder: &ObjBuilder<'_>) -> ObjPtrList<Self::Value> {
        ObjPtrList::new_iter(builder, self)
    }
}

impl<I: IntoIterator> ObjIterExt for I {}

impl<V, I> ObjPtrIterExt for I
where
    V: ObjPointee,
    I: IntoIterator<Item = Obj<V>>,
{
    type Value = V;
}
