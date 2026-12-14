use crate::{SalsaValueType, builder::BuilderInner};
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
    panic::Location,
    ptr::NonNull,
    rc::Rc,
};

thread_local! {
    static SESSION_TLS: Cell<Option<NonNull<Session>>> = const { Cell::new(None) };
}

pub struct Session {
    db: NonNull<dyn Database>,
    query_key: Option<DatabaseKeyIndex>,
    pub(crate) cache_tag: NonZeroU64,
    pub(crate) builders: RefCell<HashMap<salsa::Id, Rc<BuilderInner>>>,
    pub(crate) pending_late_init: RefCell<HashMap<u32, &'static Location<'static>>>,
}

impl fmt::Debug for Session {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Session").finish_non_exhaustive()
    }
}

impl Session {
    pub fn acquire<'db, R>(
        db: &'db dyn Database,
        ret_ty: R,
        f: impl for<'s> FnOnce(&'s Session) -> R::WithLt<'s>,
    ) -> R::WithLt<'db>
    where
        R: SalsaValueType,
    {
        let session = Session {
            db: NonNull::from(db),
            query_key: db.active_query_key(),
            cache_tag: Self::next_tls_cache_tag(),
            builders: RefCell::new(HashMap::default()),
            pending_late_init: RefCell::new(HashMap::default()),
        };

        let _guard = DropGuard::new(SESSION_TLS.replace(Some(NonNull::from(&session))), |old| {
            SESSION_TLS.set(old);
        });

        unsafe { ret_ty.upcast_lt(f(&session)) }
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

    fn next_tls_cache_tag() -> NonZeroU64 {
        thread_local! {
            static GENERATOR: Cell<u64> = const { Cell::new(1) };
        }

        GENERATOR.with(|generator| {
            let old = generator.get();
            generator.set(old.checked_add(1).expect("generated too many IDs"));
            NonZeroU64::new(old).unwrap()
        })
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

        let pending_late_init = self.pending_late_init.borrow();

        if !pending_late_init.is_empty() {
            panic!(
                "Some `LateInit`s created during this session have not been initialized: {}",
                pending_late_init
                    .values()
                    .map(|v| v.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
}
