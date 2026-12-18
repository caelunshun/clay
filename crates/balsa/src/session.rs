use crate::builder::BuilderInner;
use foldhash::HashMap;
use salsa::{
    Database, DatabaseKeyIndex,
    plumbing::{Zalsa, ZalsaDatabase, ZalsaLocal},
};
use std::{
    cell::{Cell, RefCell},
    fmt,
    mem::DropGuard,
    num::NonZeroU64,
    ptr::NonNull,
    rc::Rc,
    sync::atomic::{AtomicU64, Ordering::Relaxed},
};

thread_local! {
    static SESSION_TLS: Cell<Option<NonNull<Session>>> = const { Cell::new(None) };
}

pub const MIN_SESSION_UID: u64 = 16;

pub struct Session {
    db: NonNull<dyn Database>,
    query_key: Option<DatabaseKeyIndex>,
    pub(crate) session_uid: NonZeroU64,
    pub(crate) builders: RefCell<HashMap<salsa::Id, Rc<BuilderInner>>>,
}

impl fmt::Debug for Session {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Session").finish_non_exhaustive()
    }
}

impl Session {
    pub fn acquire<R>(db: &dyn Database, f: impl FnOnce(&Session) -> R) -> R {
        let session = Session {
            db: NonNull::from(db),
            query_key: db.active_query_key(),
            session_uid: Self::next_session_uid(),
            builders: RefCell::new(HashMap::default()),
        };

        let _guard = DropGuard::new(SESSION_TLS.replace(Some(NonNull::from(&session))), |old| {
            SESSION_TLS.set(old);
        });

        f(&session)
    }

    pub fn uid(&self) -> NonZeroU64 {
        self.session_uid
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

    fn next_session_uid() -> NonZeroU64 {
        const BATCH_SIZE: u64 = 4096;

        const {
            assert!(BATCH_SIZE.wrapping_mul((u64::MAX / BATCH_SIZE) + 1) == 0);
        }

        static GLOBAL_GEN: AtomicU64 = AtomicU64::new(0);

        thread_local! {
            static LOCAL_GEN: Cell<(u64, u64)> = const { Cell::new((0, 0)) };
        }

        let (mut curr, mut max) = LOCAL_GEN.get();

        if curr == max {
            curr = GLOBAL_GEN.fetch_add(BATCH_SIZE, Relaxed);
            max = curr + BATCH_SIZE;

            if curr < MIN_SESSION_UID {
                curr = MIN_SESSION_UID + 1;
            }
        }

        let id = curr;
        curr += 1;

        LOCAL_GEN.set((curr, max));

        NonZeroU64::new(id).unwrap()
    }

    pub(crate) fn db(&self) -> &dyn Database {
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
    }
}
