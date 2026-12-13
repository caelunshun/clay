use crate::{KeyedObj, ObjKey, ObjOwner, ObjSlot, Session};
use bumpalo::Bump;
use salsa::Database;
use std::{any::TypeId, cell::RefCell, collections::HashMap, fmt, rc::Rc};

pub struct ObjBuilder<'db> {
    session: &'db Session,
    inner: Rc<BuilderInner>,
}

pub(crate) struct BuilderInner {
    pub(crate) owner: salsa::Id,
    pub(crate) tmp_bump: Bump,
    pub(crate) entries: RefCell<HashMap<TypeId, BuilderEntry>>,
}

pub(crate) struct BuilderEntry {
    pub(crate) specify_fn:
        unsafe fn(db: *const dyn Database, owner: salsa::Id, values: &[*const ()]),
    pub(crate) values: Vec<*const ()>,
}

impl fmt::Debug for ObjBuilder<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ObjBuilder").finish_non_exhaustive()
    }
}

impl<'db> ObjBuilder<'db> {
    pub fn new(session: &'db Session, friendly_name: impl fmt::Display, namespace: u64) -> Self {
        let owner = ObjOwner::new(session, namespace, friendly_name.to_string());

        let inner = Rc::new(BuilderInner {
            owner: owner.raw_id(),
            tmp_bump: Bump::new(),
            entries: RefCell::new(HashMap::default()),
        });

        session
            .builders
            .borrow_mut()
            .insert(owner.raw_id(), inner.clone());

        Self { session, inner }
    }

    pub fn session(&self) -> &'db Session {
        self.session
    }

    pub fn owner(&self) -> ObjOwner<'db> {
        ObjOwner::from_raw_id(self.inner.owner)
    }

    pub fn alloc<K>(&self, value: K::Value) -> KeyedObj<'db, K::Value, K>
    where
        K: ObjKey<'db>,
    {
        unsafe fn specify_fn<'db, K: ObjKey<'db>>(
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
                    value.cast::<K::Value>().read()
                })
                .collect::<Vec<_>>();

            K::specify(db, ObjOwner::from_raw_id(owner), values);
        }

        let value = self.inner.tmp_bump.alloc(value) as *const K::Value;

        let mut entries = self.inner.entries.borrow_mut();

        let entry = entries.entry(K::KEY).or_insert_with(|| BuilderEntry {
            specify_fn: specify_fn::<K>,
            values: Vec::new(),
        });

        let slot = ObjSlot::new_usize(entry.values.len()).expect("too many slots");
        entry.values.push(value.cast::<()>());

        KeyedObj::from_parts(self.owner(), slot)
    }
}
