use derive_where::derive_where;
use std::{
    any::{TypeId, type_name},
    fmt, hash,
    ptr::{self, NonNull},
    sync::{
        OnceLock,
        atomic::{AtomicU32, Ordering::Relaxed},
    },
};
use thiserror::Error;

// === Public Interface === //

#[derive(Debug, Clone, Error)]
pub enum SerdeStaticDecodeError {
    #[error("ID {id} is too big")]
    NotFound { id: u32 },
    #[error(
        "expected ID {id} to be static of type {expected} but got {} defined at {}",
        (actual.header().value_type_name)(),
        actual.header().defined_at,
    )]
    MismatchedType {
        id: u32,
        expected: &'static str,
        actual: ErasedSerdeStaticEntry,
    },
}

#[derive_where(Copy, Clone)]
pub struct SerdeStatic<T: 'static> {
    entry: &'static SerdeStaticEntry<T>,
}

impl<T: 'static> hash::Hash for SerdeStatic<T> {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        (self.entry as *const SerdeStaticEntry<T>).hash(state);
    }
}

impl<T: 'static> Eq for SerdeStatic<T> {}

impl<T: 'static> PartialEq for SerdeStatic<T> {
    fn eq(&self, other: &Self) -> bool {
        ptr::addr_eq(self.entry, other.entry)
    }
}

impl<T: 'static> SerdeStatic<T> {
    pub fn encode(self) -> u32 {
        let mut id = self.entry.header.serde_id.load(Relaxed);

        if id == u32::MAX {
            ensure_ids_initialized();
            id = self.entry.header.serde_id.load(Relaxed);
        }

        id
    }

    pub fn decode(id: u32) -> Result<Self, SerdeStaticDecodeError> {
        let slot = *ensure_ids_initialized()
            .get(id as usize)
            .ok_or(SerdeStaticDecodeError::NotFound { id })?;

        let entry = slot
            .downcast::<T>()
            .ok_or(SerdeStaticDecodeError::MismatchedType {
                id,
                expected: type_name::<T>(),
                actual: slot,
            })?;

        Ok(Self { entry })
    }

    pub fn r(self) -> &'static T {
        &self.entry.value
    }
}

// === Internals === //

pub fn ensure_ids_initialized() -> &'static [ErasedSerdeStaticEntry] {
    static ONCE: OnceLock<Vec<ErasedSerdeStaticEntry>> = OnceLock::new();

    ONCE.get_or_init(|| {
        let mut entries = inventory::iter::<ErasedSerdeStaticEntry>
            .into_iter()
            .copied()
            .collect::<Vec<_>>();

        entries.sort_unstable_by_key(|v| v.header().stable_sort_key);

        assert!(entries.len() < u32::MAX as usize);

        for (idx, entry) in entries.iter().enumerate() {
            entry.header().serde_id.store(idx as u32, Relaxed);
        }

        entries
    })
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct ErasedSerdeStaticEntry {
    ptr: NonNull<SerdeEntryHeader>,
}

inventory::collect!(ErasedSerdeStaticEntry);

unsafe impl Send for ErasedSerdeStaticEntry {}
unsafe impl Sync for ErasedSerdeStaticEntry {}

impl fmt::Debug for ErasedSerdeStaticEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.header().fmt(f)
    }
}

impl ErasedSerdeStaticEntry {
    pub const fn new<T: 'static>(entry: &'static SerdeStaticEntry<T>) -> Self {
        Self {
            ptr: unsafe {
                NonNull::new_unchecked((&entry.header as *const SerdeEntryHeader).cast_mut())
            },
        }
    }

    pub const fn header(self) -> &'static SerdeEntryHeader {
        unsafe { self.ptr.as_ref() }
    }

    pub fn downcast<T: 'static>(self) -> Option<&'static SerdeStaticEntry<T>> {
        if TypeId::of::<T>() == self.header().value_type_id {
            Some(unsafe { self.ptr.cast::<SerdeStaticEntry<T>>().as_ref() })
        } else {
            None
        }
    }
}

#[repr(C)]
pub struct SerdeStaticEntry<T: 'static> {
    header: SerdeEntryHeader,
    value: T,
}

#[derive(Debug)]
pub struct SerdeEntryHeader {
    serde_id: AtomicU32,
    stable_sort_key: TypeId,
    value_type_id: TypeId,
    value_type_name: fn() -> &'static str,
    defined_at: &'static str,
}

impl<T> SerdeStaticEntry<T> {
    pub const fn new(defined_at: &'static str, stable_sort_key: TypeId, value: T) -> Self {
        Self {
            header: SerdeEntryHeader {
                serde_id: AtomicU32::new(u32::MAX),
                stable_sort_key,
                value_type_id: TypeId::of::<T>(),
                value_type_name: type_name::<T>,
                defined_at,
            },
            value,
        }
    }

    pub const fn erase(&'static self) -> ErasedSerdeStaticEntry {
        ErasedSerdeStaticEntry::new(self)
    }

    pub const fn wrap(&'static self) -> SerdeStatic<T> {
        SerdeStatic { entry: self }
    }
}

// === Macro === //

#[doc(hidden)]
pub mod serde_static_internals {
    pub use super::SerdeStaticEntry;
    pub use inventory::submit;
    pub use std::{any::TypeId, column, file, line, stringify};
}

#[macro_export]
macro_rules! serde_static {
    ($ty:ty => $($body:tt)*) => {{
        static ENTRY: $crate::serde_static_internals::SerdeStaticEntry<$ty> =
            $crate::serde_static_internals::SerdeStaticEntry::new(
                // `defined_at`
                $crate::serde_static_internals::stringify!(
                    $crate::serde_static_internals::file!(),
                    ":",
                    $crate::serde_static_internals::line!(),
                    ":",
                    $crate::serde_static_internals::column!(),
                ),
                // `stable_sort_key`
                {
                    struct Key;

                    $crate::serde_static_internals::TypeId::of::<Key>()
                },
                // `value`
                const { $($body)* },
            );

        $crate::serde_static_internals::submit! {
            ENTRY.erase()
        }

        ENTRY.wrap()
    }};
}
