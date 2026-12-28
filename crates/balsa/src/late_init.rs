use crate::{SerdeStatic, Session, session::MIN_SESSION_UID};
use core::hash;
use salsa::{Database, SalsaValue};
use std::{
    cell::UnsafeCell,
    fmt,
    mem::MaybeUninit,
    ops::Deref,
    sync::atomic::{
        AtomicU64,
        Ordering::{Acquire, Relaxed, Release},
    },
};

// === LateInit === //

const INIT_STATUS_DOING_INIT: u64 = 0;
const INIT_STATUS_INIT: u64 = 1;
const INIT_STATUS_UNINIT_NO_OWNER: u64 = 2;

const _: () = {
    assert!(MIN_SESSION_UID > INIT_STATUS_UNINIT_NO_OWNER);
};

pub struct LateInit<T> {
    uninit_owner_or_status: AtomicU64,
    value: UnsafeCell<MaybeUninit<T>>,
}

unsafe impl<T: SalsaValue> SalsaValue for LateInit<T> {}
unsafe impl<T: Send> Send for LateInit<T> {}
unsafe impl<T: Sync> Sync for LateInit<T> {}

impl<T: fmt::Debug> fmt::Debug for LateInit<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(value) = Self::get(self) {
            value.fmt(f)
        } else {
            f.write_str("<uninit>")
        }
    }
}

impl<T> From<T> for LateInit<T> {
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

impl<T: Clone> Clone for LateInit<T> {
    fn clone(&self) -> Self {
        match Self::get(self) {
            Some(value) => Self::new(value.clone()),
            None => Self::uninit(),
        }
    }
}

impl<T: hash::Hash> hash::Hash for LateInit<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

impl<T: Eq> Eq for LateInit<T> {}

impl<T: PartialEq> PartialEq for LateInit<T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T> LateInit<T> {
    pub const fn new(value: T) -> Self {
        Self {
            uninit_owner_or_status: AtomicU64::new(INIT_STATUS_INIT),
            value: UnsafeCell::new(MaybeUninit::new(value)),
        }
    }

    pub const fn uninit_untracked() -> Self {
        Self {
            uninit_owner_or_status: AtomicU64::new(INIT_STATUS_UNINIT_NO_OWNER),
            value: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    pub fn uninit() -> Self {
        Session::with_opt_attached(|db| {
            let Some(db) = db else {
                return Self::uninit_untracked();
            };

            let init_owner = db.session_uid.get();
            debug_assert!(init_owner > INIT_STATUS_UNINIT_NO_OWNER);

            Self {
                uninit_owner_or_status: AtomicU64::new(init_owner),
                value: UnsafeCell::new(MaybeUninit::uninit()),
            }
        })
    }

    #[track_caller]
    pub fn init(me: &Self, value: T) -> &T {
        let init_ticket_or_status = me.uninit_owner_or_status.load(Relaxed);

        match init_ticket_or_status {
            INIT_STATUS_DOING_INIT | INIT_STATUS_INIT => {
                panic!("already initialized");
            }
            INIT_STATUS_UNINIT_NO_OWNER => {
                // (we're properly uninit)
            }
            owner_uid => {
                assert!(
                    Session::with_opt_attached(|s| {
                        s.map(|v| v.session_uid.get()) == Some(owner_uid)
                    }),
                    "mismatched session owner"
                );
            }
        }

        if me
            .uninit_owner_or_status
            .compare_exchange(
                init_ticket_or_status,
                INIT_STATUS_DOING_INIT,
                Relaxed,
                Relaxed,
            )
            .is_err()
        {
            // (probably a race with another initializer)
            panic!("already initialized");
        }

        let out: &T = unsafe { me.value.as_mut_unchecked() }.write(value);

        me.uninit_owner_or_status.store(INIT_STATUS_INIT, Release);

        out
    }

    pub fn is_init(me: &Self) -> bool {
        me.uninit_owner_or_status.load(Relaxed) == INIT_STATUS_INIT
    }

    pub fn get(me: &Self) -> Option<&T> {
        let status = me.uninit_owner_or_status.load(Acquire);

        if status == INIT_STATUS_INIT {
            Some(unsafe { me.value.as_ref_unchecked().assume_init_ref() })
        } else {
            None
        }
    }
}

impl<T> Deref for LateInit<T> {
    type Target = T;

    #[track_caller]
    fn deref(&self) -> &Self::Target {
        Self::get(self).expect("not initialized")
    }
}
