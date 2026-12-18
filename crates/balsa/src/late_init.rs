use crate::Session;
use core::hash;
use salsa::SalsaValue;
use std::{
    cell::{Cell, UnsafeCell},
    fmt,
    mem::MaybeUninit,
    ops::Deref,
    panic::Location,
    sync::atomic::{
        AtomicU32,
        Ordering::{Acquire, Relaxed, Release},
    },
};

const INIT_STATUS_DOING_INIT: u32 = 0;
const INIT_STATUS_INIT: u32 = 1;
const INIT_STATUS_UNINIT_NO_TICKET: u32 = 2;

pub struct LateInit<T> {
    init_ticket_or_status: AtomicU32,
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
            init_ticket_or_status: AtomicU32::new(INIT_STATUS_INIT),
            value: UnsafeCell::new(MaybeUninit::new(value)),
        }
    }

    pub const fn uninit_untracked() -> Self {
        Self {
            init_ticket_or_status: AtomicU32::new(INIT_STATUS_UNINIT_NO_TICKET),
            value: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    #[track_caller]
    pub fn uninit() -> Self {
        fn gen_init_ticket() -> u32 {
            const BATCH_SIZE: u32 = 4096;

            const {
                assert!(BATCH_SIZE.wrapping_mul((u32::MAX / BATCH_SIZE) + 1) == 0);
            }

            static GLOBAL_GEN: AtomicU32 = AtomicU32::new(0);

            thread_local! {
                static LOCAL_GEN: Cell<(u32, u32)> = const { Cell::new((0, 0)) };
            }

            let (mut curr, mut max) = LOCAL_GEN.get();

            if curr == max {
                curr = GLOBAL_GEN.fetch_add(BATCH_SIZE, Relaxed);
                max = curr + BATCH_SIZE;

                if curr < INIT_STATUS_UNINIT_NO_TICKET {
                    curr = INIT_STATUS_UNINIT_NO_TICKET + 1;
                }
            }

            let id = curr;
            curr += 1;

            LOCAL_GEN.set((curr, max));

            id
        }

        let caller = Location::caller();

        Session::with_opt_attached(|db| {
            let Some(db) = db else {
                return Self::uninit_untracked();
            };

            let init_ticket = gen_init_ticket();
            debug_assert!(init_ticket > INIT_STATUS_UNINIT_NO_TICKET);

            db.pending_late_init
                .borrow_mut()
                .insert(init_ticket, caller);

            Self {
                init_ticket_or_status: AtomicU32::new(init_ticket),
                value: UnsafeCell::new(MaybeUninit::uninit()),
            }
        })
    }

    #[track_caller]
    pub fn init<'me>(s: &Session, me: &'me Self, value: T) -> &'me T {
        let init_ticket_or_status = me.init_ticket_or_status.load(Relaxed);

        match init_ticket_or_status {
            INIT_STATUS_DOING_INIT | INIT_STATUS_INIT => {
                panic!("already initialized");
            }
            INIT_STATUS_UNINIT_NO_TICKET | _ => {
                // (we're properly uninit)
            }
        }

        if me
            .init_ticket_or_status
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

        me.init_ticket_or_status.store(INIT_STATUS_INIT, Release);

        match init_ticket_or_status {
            INIT_STATUS_DOING_INIT | INIT_STATUS_INIT => unreachable!(),
            INIT_STATUS_UNINIT_NO_TICKET => {
                // (nothing to do)
            }
            ticket => {
                s.pending_late_init.borrow_mut().remove(&ticket);
            }
        }

        out
    }

    pub fn is_init(me: &Self) -> bool {
        me.init_ticket_or_status.load(Relaxed) == INIT_STATUS_INIT
    }

    pub fn get(me: &Self) -> Option<&T> {
        let status = me.init_ticket_or_status.load(Acquire);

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
