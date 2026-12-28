use smallbox::SmallBox;
use std::fmt;

// === `format_lazy` === //

#[doc(hidden)]
pub mod format_lazy_internals {
    pub use super::{ErasedFormat, format_lazy};
    pub use std::{fmt::Write, format_args, write};
}

#[macro_export]
macro_rules! format_lazy {
    (in $space:ty; $($tt:tt)*) => {
        $crate::utils::format::format_lazy_internals::ErasedFormat::<$space>::from_fn(move |f| {
            #[allow(unused)]
            use $crate::utils::format::format_lazy_internals::Write as _;
            $crate::utils::format::format_lazy_internals::write!(f, $($tt)*)
        })
    };
    ($($tt:tt)*) => {
        $crate::utils::format::format_lazy_internals::format_lazy!(in _; $($tt)*)
    };
}

pub use format_lazy;

// === Adapters === //

pub struct ErasedFormat<'a, S> {
    inner: smallbox::SmallBox<dyn 'a + fmt::Display, S>,
}

impl<'a, S> ErasedFormat<'a, S> {
    pub fn wrap(elem: impl 'a + fmt::Display) -> Self {
        Self {
            inner: smallbox::smallbox!(elem),
        }
    }

    pub fn from_fn(f: impl 'a + Fn(&mut fmt::Formatter<'_>) -> fmt::Result) -> Self {
        Self::wrap(fmt::from_fn(f))
    }
}

impl<S> fmt::Debug for ErasedFormat<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.inner.fmt(f)
    }
}

impl<S> fmt::Display for ErasedFormat<'_, S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.inner.fmt(f)
    }
}

pub fn erase_fmt_fn<'a, S>(
    f: impl 'a + Fn(&mut fmt::Formatter<'_>) -> fmt::Result,
) -> SmallBox<dyn 'a + fmt::Display, S> {
    smallbox::smallbox!(fmt::from_fn(f))
}

pub fn fmt_write(
    sink: &mut (impl ?Sized + fmt::Write),
    f: impl Fn(&mut fmt::Formatter<'_>) -> fmt::Result,
) -> fmt::Result {
    write!(sink, "{}", fmt::from_fn(f))
}

#[derive(Copy, Clone)]
pub struct DebugAsDisplay<T>(pub T);

impl<T: fmt::Display> fmt::Debug for DebugAsDisplay<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

impl<T: fmt::Display> fmt::Display for DebugAsDisplay<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
