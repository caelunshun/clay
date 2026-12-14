use crate::{ObjBuilder, ObjKey, ObjPointee, SalsaValueType, Session, salsa_value_type};
use derive_where::derive_where;
use salsa::SalsaValue;
use std::{fmt, marker::PhantomData, mem};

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

pub type Obj<'db, T> = KeyedObj<'db, T, <T as ObjPointee<'db>>::ValueKey>;
pub type ObjList<'db, T> = KeyedObj<'db, Box<[T]>, <T as ObjPointee<'db>>::ListKey>;
pub type ObjPtrList<'db, T> = KeyedObj<'db, Box<[Obj<'db, T>]>, <T as ObjPointee<'db>>::PtrListKey>;

#[derive_where(Copy, Clone, Hash, Eq, PartialEq)]
pub struct KeyedObj<'db, T, K> {
    // Make `T` covariant.
    _ty: PhantomData<fn() -> (T, K)>,
    owner: ObjOwner<'db>,
    slot: ObjSlot,
}

unsafe impl<T, K> SalsaValue for KeyedObj<'_, T, K> {}

impl<T, K> fmt::Debug for KeyedObj<'_, T, K> {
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

impl<'db, T, K> KeyedObj<'db, T, K> {
    pub fn new(builder: &ObjBuilder<'db>, value: T) -> Self
    where
        K: ObjKey<'db, Value = T>,
    {
        builder.alloc(value)
    }

    pub fn new_iter<I>(builder: &ObjBuilder<'db>, iter: impl IntoIterator<Item = I>) -> Self
    where
        K: ObjKey<'db, Value = T>,
        T: FromIterator<I>,
    {
        Self::new(builder, iter.into_iter().collect())
    }

    pub fn r(self, s: &'db Session) -> &'db T
    where
        K: ObjKey<'db, Value = T>,
    {
        K::lookup(s, self)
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
}

impl<'db, K> KeyedObj<'db, <K as ObjKey<'db>>::Value, K>
where
    K: for<'db_new> ObjKey<'db_new>,
{
    pub fn downcast_lt<'db_new>(self) -> KeyedObj<'db_new, <K as ObjKey<'db_new>>::Value, K>
    where
        'db: 'db_new,
    {
        salsa_value_type!(let for<'db_hrtb> KeyedObj<'db_hrtb, <K as ObjKey<'db_hrtb>>::Value, K>)
            .downcast_lt(self)
    }
}

pub trait ObjIterExt<'db>: Sized + IntoIterator {
    fn alloc_objs_keyed<C, K>(self, builder: &ObjBuilder<'db>) -> KeyedObj<'db, C, K>
    where
        C: FromIterator<Self::Item>,
        K: ObjKey<'db, Value = C>,
    {
        KeyedObj::new_iter(builder, self)
    }

    fn alloc_objs(self, builder: &ObjBuilder<'db>) -> ObjList<'db, Self::Item>
    where
        Self::Item: ObjPointee<'db>,
    {
        ObjList::new_iter(builder, self)
    }
}

pub trait ObjPtrIterExt<'db>: Sized + IntoIterator<Item = Obj<'db, Self::Value>> {
    type Value: ObjPointee<'db>;

    fn alloc_ptr_objs(self, builder: &ObjBuilder<'db>) -> ObjPtrList<'db, Self::Value> {
        ObjPtrList::new_iter(builder, self)
    }
}

impl<'db, I: IntoIterator> ObjIterExt<'db> for I {}

impl<'db, V, I> ObjPtrIterExt<'db> for I
where
    V: ObjPointee<'db>,
    I: IntoIterator<Item = Obj<'db, V>>,
{
    type Value = V;
}
