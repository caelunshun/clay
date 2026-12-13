use bumpalo::Bump;
use std::{cell::UnsafeCell, ops::Deref, rc::Rc};

thread_local! {
    static LOCAL_SCRATCH: Rc<UnsafeCell<Bump>> = Rc::default();
}

#[derive(Clone)]
pub struct ScratchBump {
    inner: Rc<UnsafeCell<Bump>>,
}

impl Default for ScratchBump {
    fn default() -> Self {
        Self {
            inner: LOCAL_SCRATCH.with(|rc| rc.clone()),
        }
    }
}

impl Deref for ScratchBump {
    type Target = Bump;

    fn deref(&self) -> &Self::Target {
        unsafe { self.inner.as_ref_unchecked() }
    }
}

impl Drop for ScratchBump {
    fn drop(&mut self) {
        if Rc::strong_count(&self.inner) == 2 {
            unsafe {
                // Safety: resetting the bump doesn't call to userland and we're singlethreaded.
                self.inner.as_mut_unchecked()
            }
            .reset();
        }
    }
}
