use crate::{
    base::{Diag, ErrorGuaranteed},
    semantic::infer::{ClauseCx, ClausePrettyFmtOpts, ToDebugTree},
};
use bytemuck::{TransparentWrapper, TransparentWrapperAlloc as _};
use derive_where::derive_where;
use std::{
    cell::{Cell, OnceCell},
    fmt,
    marker::PhantomData,
    mem,
    panic::Location,
    rc::Rc,
};

// === Promise === //

#[derive(Debug, Clone, Default)]
pub struct PromiseProbe {
    had_error: Rc<Cell<bool>>,
}

impl PromiseProbe {
    pub fn signal_error(&self) {
        self.had_error.set(true);
    }

    pub fn had_error(&self) -> bool {
        self.had_error.get()
    }
}

pub type MultiPromise<'db, E> = Promise<'db, Vec<E>>;

#[must_use]
#[derive(SalsaValue)]
pub struct Promise<'db, E: 'db> {
    builder: Rc<dyn 'db + PromiseNodeBuilder<'db, Error = E>>,
}

impl<'db, E: 'db> Promise<'db, E> {
    pub fn new() -> (Self, PromiseHandle<'db, E>) {
        let node = Rc::new(PromiseNodeOrigin::default());

        let promise = Promise {
            builder: node.clone(),
        };
        let handle = PromiseHandle { promise: node };

        (promise, handle)
    }

    pub fn trivial() -> Self {
        Promise {
            builder: Rc::new(PromiseNodeTrivial::default()),
        }
    }

    pub fn filter_map<E2, F>(self, f: F) -> Promise<'db, E2>
    where
        E2: 'db,
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> Result<E2, ErrorGuaranteed>,
    {
        let node = Rc::new(PromiseNodeFilterMapper::<E, E2, F> {
            _ty: PhantomData,
            target: LateBoundPromiseNodeTarget::default(),
            mapper: Cell::new(Some(f)),
            already_accepted_during_build: self.builder.already_accepted_during_build(),
        });

        self.builder
            .set_target(BoundPromiseNodeTarget::new(node.clone(), 0));

        Promise { builder: node }
    }

    // TODO: Use proper reporting machinery
    pub fn filter_delay_bug<E2, F>(self, f: F) -> Promise<'db, E2>
    where
        E: fmt::Debug,
        E2: 'db,
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> Result<E2, E>,
    {
        self.filter_map(move |ccx, err| match f(ccx, err) {
            Ok(mapped) => Ok(mapped),
            Err(orig) => Err(Diag::anon_err(format_args!("{orig:#?}"))
                .to_delay_bug()
                .emit()),
        })
    }

    pub fn map<E2, F>(self, f: F) -> Promise<'db, E2>
    where
        E2: 'db,
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> E2,
    {
        self.filter_map(move |ccx, err| Ok(f(ccx, err)))
    }

    pub fn remediate<F>(self, f: F) -> Self
    where
        F: 'db + FnOnce(&mut ClauseCx<'db>, &mut E),
    {
        self.map(move |ccx, mut error| {
            f(ccx, &mut error);
            error
        })
    }

    pub fn join(self, builder: &mut impl JoinablePromise<'db, E>) {
        builder.push(self);
    }

    pub fn report_with<F>(self, f: F)
    where
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> ErrorGuaranteed,
    {
        self.builder.set_target(BoundPromiseNodeTarget::new(
            Rc::new(PromiseNodeReportSink::<E, F> {
                _ty: PhantomData,
                reporter: Cell::new(Some(f)),
            }),
            0,
        ));
    }

    // TODO: Use proper reporting machinery
    pub fn report_loud(self)
    where
        E: ToDebugTree,
    {
        self.report_with(|ccx, err| {
            Diag::anon_err(format!(
                "\n{}",
                err.to_debug_tree(&ccx.pretty(ClausePrettyFmtOpts { verbose: true }))
            ))
            .emit()
        });
    }

    // TODO: Use proper reporting machinery
    pub fn report_delay_bug(self)
    where
        E: ToDebugTree,
    {
        self.report_with(|ccx, err| {
            Diag::anon_err(format!(
                "\n{}",
                err.to_debug_tree(&ccx.pretty(ClausePrettyFmtOpts { verbose: true }))
            ))
            .to_delay_bug()
            .emit()
        });
    }

    #[track_caller]
    pub fn report_never(self)
    where
        E: ToDebugTree,
    {
        self.report_never_at(Location::caller());
    }

    pub fn report_never_at(self, location: &'static Location<'static>)
    where
        E: ToDebugTree,
    {
        self.report_with(move |ccx, err| {
            unreachable!(
                "report_never at {location}:\n{}",
                err.to_debug_tree(&ccx.pretty(ClausePrettyFmtOpts { verbose: true }))
            )
        });
    }

    pub fn probe(self, probe: PromiseProbe) {
        self.builder.set_target(BoundPromiseNodeTarget::new(
            Rc::new(PromiseNodeProbeSink::<E> {
                _ty: PhantomData,
                probe,
            }),
            0,
        ));
    }

    pub fn forward(self, ccx: &mut ClauseCx<'db>, handle: PromiseHandle<'db, E>) {
        if self.builder.already_accepted_during_build() {
            handle.accept_now(ccx);
            return;
        }

        self.builder.set_target(BoundPromiseNodeTarget::new(
            Rc::new(PromiseNodeForwardSink::<'db, E> { handle }),
            0,
        ));
    }

    pub fn and_value<T>(self, value: T) -> PromiseValue<'db, T, E> {
        PromiseValue::new(value, self)
    }
}

impl<'db, E: 'db> MultiPromise<'db, E> {
    pub fn flat_join(self, builder: &mut MultiPromiseBuilder<'db, E>) {
        builder.push_flat(self);
    }
}

pub type MultiPromiseValue<'db, T, E> = PromiseValue<'db, T, Vec<E>>;

#[must_use]
#[derive(SalsaValue)]
pub struct PromiseValue<'db, T, E: 'db> {
    pub value: T,
    pub promise: Promise<'db, E>,
}

impl<'db, T, E: 'db> PromiseValue<'db, T, E> {
    pub fn new(value: T, promise: Promise<'db, E>) -> Self {
        Self { value, promise }
    }

    pub fn trivial(value: T) -> Self {
        Self {
            value,
            promise: Promise::trivial(),
        }
    }

    pub fn map_value<V>(self, f: impl FnOnce(T) -> V) -> PromiseValue<'db, V, E> {
        PromiseValue {
            value: f(self.value),
            promise: self.promise,
        }
    }

    pub fn map_promise<E2: 'db>(
        self,
        f: impl FnOnce(Promise<'db, E>) -> Promise<'db, E2>,
    ) -> PromiseValue<'db, T, E2> {
        PromiseValue {
            value: self.value,
            promise: f(self.promise),
        }
    }

    pub fn finish_promise(self, f: impl FnOnce(Promise<'db, E>)) -> T {
        f(self.promise);
        self.value
    }

    // Forwards
    pub fn filter_map<E2, F>(self, f: F) -> PromiseValue<'db, T, E2>
    where
        E2: 'db,
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> Result<E2, ErrorGuaranteed>,
    {
        self.map_promise(|p| p.filter_map(f))
    }

    pub fn filter_delay_bug<E2, F>(self, f: F) -> PromiseValue<'db, T, E2>
    where
        E: fmt::Debug,
        E2: 'db,
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> Result<E2, E>,
    {
        self.map_promise(|p| p.filter_delay_bug(f))
    }

    pub fn map<E2, F>(self, f: F) -> PromiseValue<'db, T, E2>
    where
        E2: 'db,
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> E2,
    {
        self.map_promise(|p| p.map(f))
    }

    pub fn remediate<F>(self, f: F) -> Self
    where
        F: 'db + FnOnce(&mut ClauseCx<'db>, &mut E),
    {
        self.map_promise(|p| p.remediate(f))
    }

    pub fn join(self, builder: &mut impl JoinablePromise<'db, E>) -> T {
        self.finish_promise(|p| p.join(builder))
    }

    pub fn report_with<F>(self, f: F) -> T
    where
        F: 'db + FnOnce(&mut ClauseCx<'db>, E) -> ErrorGuaranteed,
    {
        self.finish_promise(|p| p.report_with(f))
    }

    pub fn report_loud(self) -> T
    where
        E: ToDebugTree,
    {
        self.finish_promise(|p| p.report_loud())
    }

    pub fn report_delay_bug(self) -> T
    where
        E: ToDebugTree,
    {
        self.finish_promise(|p| p.report_delay_bug())
    }

    #[track_caller]
    pub fn report_never(self) -> T
    where
        E: ToDebugTree,
    {
        self.report_never_at(Location::caller())
    }

    pub fn report_never_at(self, location: &'static Location<'static>) -> T
    where
        E: ToDebugTree,
    {
        self.finish_promise(|p| p.report_never_at(location))
    }

    pub fn probe(self, probe: PromiseProbe) -> T {
        self.finish_promise(|p| p.probe(probe))
    }

    pub fn forward(self, ccx: &mut ClauseCx<'db>, handle: PromiseHandle<'db, E>) -> T {
        self.finish_promise(|p| p.forward(ccx, handle))
    }
}

impl<'db, T, E: 'db> MultiPromiseValue<'db, T, E> {
    pub fn flat_join(self, builder: &mut MultiPromiseBuilder<'db, E>) -> T {
        self.finish_promise(|p| p.flat_join(builder))
    }
}

// === PromiseHandle === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum PromiseMode {
    /// The context resolves promises and produces diagnostics when a promise is accepted or
    /// rejected. This is done only for the canonical context used for analysis.
    RootContext,

    /// The context never resolves promises and, instead, only notifies probes of errors when a
    /// promise is accepted or rejected. This is done only for all fork contexts used for probing an
    /// action.
    ProbeContext,
}

impl PromiseMode {
    pub fn is_root(self) -> bool {
        matches!(self, Self::RootContext)
    }
}

#[derive_where(Clone)]
#[derive(SalsaValue)]
pub struct PromiseHandle<'db, E: 'db> {
    promise: Rc<PromiseNodeOrigin<'db, E>>,
}

impl<'db, E: 'db> fmt::Debug for PromiseHandle<'db, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PromiseHandle").finish_non_exhaustive()
    }
}

impl<'db, E: 'db> PromiseHandle<'db, E> {
    pub fn accept_now(&self, ccx: &mut ClauseCx<'db>) {
        match ccx.promise_mode() {
            PromiseMode::RootContext => self.promise.accept_on_root(ccx),
            PromiseMode::ProbeContext => {
                // (probes don't care)
            }
        }
    }

    pub fn reject_now(&self, ccx: &mut ClauseCx<'db>, error: E) {
        match ccx.promise_mode() {
            PromiseMode::RootContext => self.promise.reject_on_root(ccx, error),
            PromiseMode::ProbeContext => self.promise.reject_on_fork(),
        }
    }

    pub fn accept_now_if_not_rejected(&self, ccx: &mut ClauseCx<'db>) {
        match ccx.promise_mode() {
            PromiseMode::RootContext => {
                if !self.promise.already_report_resolved.get() {
                    self.promise.accept_on_root(ccx);
                }
            }
            PromiseMode::ProbeContext => {
                // (accept has no effect here)
            }
        }
    }

    pub fn queue_accept(&self, queue: &mut PromiseResolutionQueue<'db>) {
        queue.queue_accept(self.clone());
    }

    pub fn queue_reject(&self, queue: &mut PromiseResolutionQueue<'db>, error: E)
    where
        E: Clone,
    {
        queue.queue_reject(self.clone(), error);
    }
}

pub trait AnyPromiseHandle<'db> {
    fn accept(&self, ccx: &mut ClauseCx<'db>);
}

impl<'db, E: 'db> AnyPromiseHandle<'db> for PromiseHandle<'db, E> {
    fn accept(&self, ccx: &mut ClauseCx<'db>) {
        self.accept_now(ccx);
    }
}

// === Promise Joiners === //

pub trait JoinablePromise<'db, E: 'db>: Sized {
    fn push(&mut self, promise: Promise<'db, E>);

    fn push_handle(&mut self) -> PromiseHandle<'db, E> {
        let (promise, handle) = Promise::new();
        self.push(promise);
        handle
    }

    fn with(mut self, promise: Promise<'db, E>) -> Self {
        self.push(promise);
        self
    }

    fn extend(&mut self, promises: impl IntoIterator<Item = Promise<'db, E>>) {
        for promise in promises {
            self.push(promise);
        }
    }

    fn with_many(mut self, promises: impl IntoIterator<Item = Promise<'db, E>>) -> Self {
        self.extend(promises);
        self
    }
}

#[derive(SalsaValue)]
pub struct RawMultiPromiseBuilder<'db, A: 'db> {
    node: Rc<PromiseNodeJoiner<'db, A>>,
}

impl<'db, A: 'db> Default for RawMultiPromiseBuilder<'db, A> {
    fn default() -> Self {
        let node = Rc::new(PromiseNodeJoiner {
            target: LateBoundPromiseNodeTarget::default(),
            // Initialized during `finish`.
            err_resolutions: Cell::new(None),
            all_resolutions_remaining: Cell::new(0),
            poisoned_with_err: Cell::new(false),
        });

        Self { node }
    }
}

impl<'db, A: 'db> RawMultiPromiseBuilder<'db, A> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push<E, F>(&mut self, target: Promise<'db, E>, userdata: u32, initializer: F)
    where
        E: 'db,
        F: 'static + Copy + Fn(&mut A, E, u32),
    {
        if !target.builder.already_accepted_during_build() {
            self.node.all_resolutions_remaining.update(|v| v + 1);
        }

        target.builder.set_target(BoundPromiseNodeTarget::new(
            self.node.clone().target(initializer),
            userdata,
        ));
    }

    pub fn with<E, F>(mut self, target: Promise<'db, E>, userdata: u32, initializer: F) -> Self
    where
        E: 'db,
        F: 'static + Copy + Fn(&mut A, E, u32),
    {
        self.push(target, userdata, initializer);
        self
    }

    pub fn finish(self, err_resolutions: A) -> Promise<'db, A> {
        self.node.err_resolutions.set(Some(err_resolutions));

        Promise { builder: self.node }
    }
}

#[derive_where(Default)]
#[derive(SalsaValue)]
pub struct MultiPromiseBuilder<'db, E: 'db> {
    builder: RawMultiPromiseBuilder<'db, Vec<E>>,
}

impl<'db, E: 'db> MultiPromiseBuilder<'db, E> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push_flat(&mut self, promise: MultiPromise<'db, E>) {
        self.builder.push(promise, 0, |aggregate, errors, _idx| {
            aggregate.extend(errors);
        });
    }

    pub fn finish(self) -> MultiPromise<'db, E> {
        self.builder.finish(Vec::new())
    }
}

impl<'db, E: 'db> JoinablePromise<'db, E> for MultiPromiseBuilder<'db, E> {
    fn push(&mut self, promise: Promise<'db, E>) {
        self.builder.push(promise, 0, |aggregate, error, _idx| {
            aggregate.push(error);
        });
    }
}

#[derive_where(Default)]
#[derive(SalsaValue)]
pub struct FixedMultiPromiseBuilder<'db, E: 'db> {
    builder: RawMultiPromiseBuilder<'db, Vec<Option<E>>>,
    len: u32,
}

impl<'db, E: 'db> FixedMultiPromiseBuilder<'db, E> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn finish(self) -> Promise<'db, Vec<Option<E>>> {
        self.builder.finish((0..self.len).map(|_| None).collect())
    }
}

impl<'db, E: 'db> JoinablePromise<'db, E> for FixedMultiPromiseBuilder<'db, E> {
    fn push(&mut self, promise: Promise<'db, E>) {
        let idx = self.len;
        self.len += 1;

        self.builder.push(promise, idx, |aggregate, error, idx| {
            aggregate[idx as usize] = Some(error);
        });
    }
}

#[doc(hidden)]
pub mod typed_joiner_internals {
    use super::RawMultiPromiseBuilder;
    pub use std::option::Option;

    pub fn new_raw_builder_with_hint<'db, A: 'db>(_f: fn() -> A) -> RawMultiPromiseBuilder<'db, A> {
        RawMultiPromiseBuilder::new()
    }
}

#[macro_export]
macro_rules! typed_joiner {
    (
        $( let $dep_name:ident = $dep:expr; )*
        |$ccx:ident|
        $($body:tt)*
    ) => {{
        #[allow(non_camel_case_types)]
        struct ErrAggregate<$($dep_name),*> {
            $($dep_name: $crate::semantic::infer::typed_joiner_internals::Option<$dep_name>,)*
        }

        $crate::semantic::infer::typed_joiner_internals::new_raw_builder_with_hint(|| ErrAggregate {
                $($dep_name: $crate::semantic::infer::typed_joiner_internals::Option::None,)*
            })
            $(.with($dep, 0u32, |aggregate, value, _idx| {
                aggregate.$dep_name = $crate::semantic::infer::typed_joiner_internals::Option::Some(
                    value
                );
            }))*
            .finish(ErrAggregate {
                $($dep_name: $crate::semantic::infer::typed_joiner_internals::Option::None,)*
            })
            .map(#[allow(unused)] move |$ccx, ErrAggregate { $($dep_name),* }| {
                $($body)*
            })
    }};
}

// === Promise Nodes === //

trait PromiseNodeBuilder<'db> {
    type Error: Sized;

    fn set_target(&self, target: BoundPromiseNodeTarget<'db, Self::Error>);

    fn already_accepted_during_build(&self) -> bool;
}

trait PromiseNodeTarget<'db> {
    type Error: Sized;

    /// Resolves the promise and its downstream promises as accepted, potentially producing a
    /// report. This method assumes the promise has been connected to a sink. This method can only
    /// be called once.
    fn accept_on_root(&self, ccx: &mut ClauseCx<'db>, userdata: u32);

    /// Resolves the promise and its downstream promises as rejected, potentially producing a
    /// report. This method assumes the promise has been connected to a sink. This method can only
    /// be called once.
    fn reject_on_root(&self, ccx: &mut ClauseCx<'db>, error: Self::Error, userdata: u32);

    /// Resolves the promise and its downstream promises as rejected if the sink is sink is a probe.
    /// This method can (well, technically, should) only be called once.
    fn reject_on_fork(&self);
}

#[derive_where(Default)]
#[derive(SalsaValue)]
struct LateBoundPromiseNodeTarget<'db, E> {
    target: OnceCell<BoundPromiseNodeTarget<'db, E>>,
}

impl<'db, E> LateBoundPromiseNodeTarget<'db, E> {
    fn bind(&self, target: BoundPromiseNodeTarget<'db, E>) {
        self.target.set(target).ok().expect("bound more than once")
    }

    fn get(&self) -> &BoundPromiseNodeTarget<'db, E> {
        self.target.get().expect("incomplete promise")
    }
}

#[derive(SalsaValue)]
struct BoundPromiseNodeTarget<'db, E> {
    receiver: Rc<dyn 'db + PromiseNodeTarget<'db, Error = E>>,
    userdata: u32,
}

impl<'db, E> BoundPromiseNodeTarget<'db, E> {
    pub fn new(receiver: Rc<dyn 'db + PromiseNodeTarget<'db, Error = E>>, userdata: u32) -> Self {
        Self { receiver, userdata }
    }

    pub fn accept_on_root(&self, ccx: &mut ClauseCx<'db>) {
        self.receiver.accept_on_root(ccx, self.userdata);
    }

    pub fn reject_on_root(&self, ccx: &mut ClauseCx<'db>, error: E) {
        self.receiver.reject_on_root(ccx, error, self.userdata);
    }

    pub fn reject_on_fork(&self) {
        self.receiver.reject_on_fork();
    }
}

#[derive_where(Default)]
#[derive(SalsaValue)]
struct PromiseNodeOrigin<'db, E> {
    target: LateBoundPromiseNodeTarget<'db, E>,
    already_report_resolved: Cell<bool>,
    already_probe_resolved: Cell<bool>,
}

impl<'db, E> PromiseNodeBuilder<'db> for PromiseNodeOrigin<'db, E> {
    type Error = E;

    fn set_target(&self, target: BoundPromiseNodeTarget<'db, Self::Error>) {
        self.target.bind(target);
    }

    fn already_accepted_during_build(&self) -> bool {
        false
    }
}

impl<'db, E> PromiseNodeOrigin<'db, E> {
    fn accept_on_root(&self, ccx: &mut ClauseCx<'db>) {
        assert!(
            !self.already_report_resolved.replace(true),
            "cannot report-resolve promise more than once"
        );

        self.target.get().accept_on_root(ccx)
    }

    fn reject_on_root(&self, ccx: &mut ClauseCx<'db>, error: E) {
        assert!(
            !self.already_report_resolved.replace(true),
            "cannot report-resolve promise more than once"
        );

        self.target.get().reject_on_root(ccx, error)
    }

    fn reject_on_fork(&self) {
        if self.already_probe_resolved.replace(true) {
            return;
        }

        self.target.get().reject_on_fork();
    }
}

#[derive_where(Default)]
#[derive(SalsaValue)]
struct PromiseNodeTrivial<'db, E> {
    _ty: PhantomData<fn(&'db (), E) -> (&'db (), E)>,
}

impl<'db, E> PromiseNodeBuilder<'db> for PromiseNodeTrivial<'db, E> {
    type Error = E;

    fn set_target(&self, _target: BoundPromiseNodeTarget<'db, Self::Error>) {
        // (no-op)
    }

    fn already_accepted_during_build(&self) -> bool {
        true
    }
}

#[derive(SalsaValue)]
struct PromiseNodeJoiner<'db, A> {
    target: LateBoundPromiseNodeTarget<'db, A>,
    err_resolutions: Cell<Option<A>>,
    all_resolutions_remaining: Cell<u32>,
    poisoned_with_err: Cell<bool>,
}

impl<'db, A> PromiseNodeBuilder<'db> for PromiseNodeJoiner<'db, A> {
    type Error = A;

    fn set_target(&self, target: BoundPromiseNodeTarget<'db, Self::Error>) {
        self.target.bind(target);
    }

    fn already_accepted_during_build(&self) -> bool {
        self.all_resolutions_remaining.get() == 0
    }
}

impl<'db, A> PromiseNodeJoiner<'db, A> {
    fn target<E, F>(
        self: Rc<Self>,
        initializer: F,
    ) -> Rc<dyn 'db + PromiseNodeTarget<'db, Error = E>>
    where
        A: 'db,
        E: 'db,
        F: 'static + Copy + Fn(&mut A, E, u32),
    {
        #[derive(TransparentWrapper)]
        #[repr(transparent)]
        #[transparent(PromiseNodeJoiner<'db, A>)]
        #[derive(SalsaValue)]
        struct NodeTarget<'db, A, E, F> {
            _ty: PhantomData<fn(E, F) -> (E, F)>,
            inner: PromiseNodeJoiner<'db, A>,
        }

        impl<'db, A, E, F> PromiseNodeTarget<'db> for NodeTarget<'db, A, E, F>
        where
            F: 'static + Copy + Fn(&mut A, E, u32),
        {
            type Error = E;

            fn accept_on_root(&self, ccx: &mut ClauseCx<'db>, userdata: u32) {
                self.resolve_child(ccx, userdata, None);
            }

            fn reject_on_root(&self, ccx: &mut ClauseCx<'db>, error: Self::Error, userdata: u32) {
                self.resolve_child(ccx, userdata, Some(error));
            }

            fn reject_on_fork(&self) {
                self.inner.target.get().reject_on_fork();
            }
        }

        impl<'db, A, E, F> NodeTarget<'db, A, E, F>
        where
            F: 'static + Copy + Fn(&mut A, E, u32),
        {
            fn resolve_child(&self, ccx: &mut ClauseCx<'db>, idx: u32, resolution: Option<E>) {
                if resolution.is_some() {
                    self.inner.poisoned_with_err.set(true);
                }

                let mut resolutions = self.inner.err_resolutions.take().unwrap();

                let initializer = unsafe {
                    // `mem::conjure_zst` at home
                    #[allow(clippy::uninit_assumed_init)]
                    mem::MaybeUninit::<F>::uninit().assume_init()
                };

                if let Some(resolution) = resolution {
                    initializer(&mut resolutions, resolution, idx);
                }

                self.inner.all_resolutions_remaining.update(|v| v - 1);

                if self.inner.all_resolutions_remaining.get() > 0 {
                    self.inner.err_resolutions.set(Some(resolutions));
                    return;
                }

                if self.inner.poisoned_with_err.get() {
                    self.inner.target.get().reject_on_root(ccx, resolutions);
                } else {
                    self.inner.target.get().accept_on_root(ccx);
                }
            }
        }

        const {
            assert!(mem::size_of::<F>() == 0, "`initializer` must be a ZST");
        }

        // `initializer` served its purpose of acting as a proof of safe inhabitance of `F`.
        _ = initializer;

        NodeTarget::<A, E, F>::wrap_rc(self)
    }
}

#[derive(SalsaValue)]
struct PromiseNodeFilterMapper<'db, E1, E2, F>
where
    F: FnOnce(&mut ClauseCx<'db>, E1) -> Result<E2, ErrorGuaranteed>,
{
    _ty: PhantomData<fn(E1) -> E1>,
    target: LateBoundPromiseNodeTarget<'db, E2>,
    mapper: Cell<Option<F>>,
    already_accepted_during_build: bool,
}

impl<'db, E1, E2, F> PromiseNodeBuilder<'db> for PromiseNodeFilterMapper<'db, E1, E2, F>
where
    F: FnOnce(&mut ClauseCx<'db>, E1) -> Result<E2, ErrorGuaranteed>,
{
    type Error = E2;

    fn set_target(&self, target: BoundPromiseNodeTarget<'db, Self::Error>) {
        self.target.bind(target);
    }

    fn already_accepted_during_build(&self) -> bool {
        self.already_accepted_during_build
    }
}

impl<'db, E1, E2, F> PromiseNodeTarget<'db> for PromiseNodeFilterMapper<'db, E1, E2, F>
where
    F: FnOnce(&mut ClauseCx<'db>, E1) -> Result<E2, ErrorGuaranteed>,
{
    type Error = E1;

    fn accept_on_root(&self, ccx: &mut ClauseCx<'db>, _userdata: u32) {
        self.target.get().accept_on_root(ccx);
    }

    fn reject_on_root(&self, ccx: &mut ClauseCx<'db>, error: Self::Error, _userdata: u32) {
        match self.mapper.take().unwrap()(ccx, error) {
            Ok(error) => self.target.get().reject_on_root(ccx, error),
            Err(ErrorGuaranteed) => self.target.get().accept_on_root(ccx),
        }
    }

    fn reject_on_fork(&self) {
        self.target.get().reject_on_fork();
    }
}

#[derive(SalsaValue)]
struct PromiseNodeReportSink<'db, E, F>
where
    F: FnOnce(&mut ClauseCx<'db>, E) -> ErrorGuaranteed,
{
    _ty: PhantomData<fn(&'db (), E) -> (&'db (), E)>,
    reporter: Cell<Option<F>>,
}

impl<'db, E, F> PromiseNodeTarget<'db> for PromiseNodeReportSink<'db, E, F>
where
    F: FnOnce(&mut ClauseCx<'db>, E) -> ErrorGuaranteed,
{
    type Error = E;

    fn accept_on_root(&self, _ccx: &mut ClauseCx<'db>, _userdata: u32) {
        // (no-op)
    }

    fn reject_on_root(&self, ccx: &mut ClauseCx<'db>, error: Self::Error, _userdata: u32) {
        self.reporter.take().expect("already rejected")(ccx, error);
    }

    fn reject_on_fork(&self) {
        // (no-op)
    }
}

struct PromiseNodeProbeSink<E> {
    _ty: PhantomData<fn(E) -> E>,
    probe: PromiseProbe,
}

impl<'db, E> PromiseNodeTarget<'db> for PromiseNodeProbeSink<E> {
    type Error = E;

    fn accept_on_root(&self, _ccx: &mut ClauseCx<'db>, _userdata: u32) {
        // (no-op)
    }

    fn reject_on_root(&self, _ccx: &mut ClauseCx<'db>, _error: Self::Error, _userdata: u32) {
        // (no-op)
    }

    fn reject_on_fork(&self) {
        self.probe.signal_error();
    }
}

#[derive(SalsaValue)]
struct PromiseNodeForwardSink<'db, E> {
    handle: PromiseHandle<'db, E>,
}

impl<'db, E> PromiseNodeTarget<'db> for PromiseNodeForwardSink<'db, E> {
    type Error = E;

    fn accept_on_root(&self, ccx: &mut ClauseCx<'db>, _userdata: u32) {
        self.handle.promise.accept_on_root(ccx);
    }

    fn reject_on_root(&self, ccx: &mut ClauseCx<'db>, error: Self::Error, _userdata: u32) {
        self.handle.promise.reject_on_root(ccx, error);
    }

    fn reject_on_fork(&self) {
        self.handle.promise.reject_on_fork();
    }
}

// === PromiseResolutionQueue === //

#[derive(Default)]
#[must_use]
#[derive(SalsaValue)]
pub struct PromiseResolutionQueue<'db> {
    resolutions: Vec<Box<dyn 'db + AnyPromiseResolution<'db>>>,
}

trait AnyPromiseResolution<'db> {
    fn clone_boxed(&self) -> Box<dyn 'db + AnyPromiseResolution<'db>>;

    fn resolve(self: Box<Self>, ccx: &mut ClauseCx<'db>);
}

impl Clone for PromiseResolutionQueue<'_> {
    fn clone(&self) -> Self {
        Self {
            resolutions: self.resolutions.iter().map(|v| v.clone_boxed()).collect(),
        }
    }
}

impl<'db> PromiseResolutionQueue<'db> {
    pub fn queue_accept<E: 'db>(&mut self, handle: PromiseHandle<'db, E>) {
        #[derive_where(Clone)]
        #[derive(SalsaValue)]
        struct Resolution<'db, E> {
            handle: PromiseHandle<'db, E>,
        }

        impl<'db, E: 'db> AnyPromiseResolution<'db> for Resolution<'db, E> {
            fn clone_boxed(&self) -> Box<dyn 'db + AnyPromiseResolution<'db>> {
                Box::new((*self).clone())
            }

            fn resolve(self: Box<Self>, ccx: &mut ClauseCx<'db>) {
                self.handle.accept_now(ccx);
            }
        }

        self.resolutions.push(Box::new(Resolution { handle }));
    }

    pub fn queue_reject<E: 'db + Clone>(&mut self, handle: PromiseHandle<'db, E>, error: E) {
        #[derive(Clone, SalsaValue)]
        struct Resolution<'db, E: 'db> {
            handle: PromiseHandle<'db, E>,
            error: E,
        }

        impl<'db, E: 'db + Clone> AnyPromiseResolution<'db> for Resolution<'db, E> {
            fn clone_boxed(&self) -> Box<dyn 'db + AnyPromiseResolution<'db>> {
                Box::new((*self).clone())
            }

            fn resolve(self: Box<Self>, ccx: &mut ClauseCx<'db>) {
                self.handle.reject_now(ccx, self.error);
            }
        }

        self.resolutions
            .push(Box::new(Resolution { handle, error }));
    }

    pub fn flush(self, ccx: &mut ClauseCx<'db>) {
        for resolution in self.resolutions {
            resolution.resolve(ccx);
        }
    }
}
