use bytemuck::TransparentWrapper;
use std::{marker::PhantomData, ops::ControlFlow};

// === Trait === //

pub fn cx_iter_fn<C: ?Sized, I>(
    f: impl FnMut(&mut C) -> Option<I>,
) -> impl CxIterator<C, Item = I> {
    struct Adapter<F, C, I>
    where
        C: ?Sized,
        F: FnMut(&mut C) -> Option<I>,
    {
        _ty: PhantomData<fn(C) -> I>,
        f: F,
    }

    impl<F, C, I> CxIterator<C> for Adapter<F, C, I>
    where
        C: ?Sized,
        F: FnMut(&mut C) -> Option<I>,
    {
        type Item = I;

        fn next(&mut self, cx: &mut C) -> Option<Self::Item> {
            (self.f)(cx)
        }
    }

    Adapter {
        _ty: PhantomData,
        f,
    }
}

pub trait CxIterator<C: ?Sized> {
    type Item;

    // note: this iterator cannot lend its context in its `Item`.
    fn next(&mut self, cx: &mut C) -> Option<Self::Item>;

    fn map_cx<F, C2>(self, f: F) -> CxMapCxIterator<Self, F>
    where
        Self: Sized,
        F: FnMut(&mut C2) -> &mut C,
    {
        CxMapCxIterator {
            iter: self,
            mapper: f,
        }
    }

    fn bind(self, cx: &mut C) -> BindCxIterator<'_, Self, C>
    where
        Self: Sized,
    {
        BindCxIterator { iter: self, cx }
    }

    fn for_each<B>(
        &mut self,
        cx: &mut C,
        mut f: impl FnMut((&mut C, Self::Item)) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        while let Some(curr) = self.next(cx) {
            f((cx, curr))?;
        }

        ControlFlow::Continue(())
    }
}

impl<C, I> CxIterator<C> for &'_ mut I
where
    C: ?Sized,
    I: ?Sized + CxIterator<C>,
{
    type Item = I::Item;

    fn next(&mut self, cx: &mut C) -> Option<Self::Item> {
        (**self).next(cx)
    }
}

pub struct BindCxIterator<'a, I, C>
where
    I: CxIterator<C>,
    C: ?Sized,
{
    pub iter: I,
    pub cx: &'a mut C,
}

impl<I, C> Iterator for BindCxIterator<'_, I, C>
where
    I: CxIterator<C>,
    C: ?Sized,
{
    type Item = I::Item;

    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next(self.cx)
    }
}

pub struct CxIteratorNever<I>(!, PhantomData<fn() -> I>);

impl<C: ?Sized, I> CxIterator<C> for CxIteratorNever<I> {
    type Item = I;

    fn next(&mut self, cx: &mut C) -> Option<Self::Item> {
        _ = cx;
        self.0
    }
}

// === Combinators === //

#[derive(Debug, Clone)]
pub struct CxMapCxIterator<I, F> {
    pub iter: I,
    pub mapper: F,
}

impl<I, F, C1, C2> CxIterator<C1> for CxMapCxIterator<I, F>
where
    I: CxIterator<C2>,
    F: FnMut(&mut C1) -> &mut C2,
    C1: ?Sized,
    C2: ?Sized,
{
    type Item = I::Item;

    fn next(&mut self, cx: &mut C1) -> Option<Self::Item> {
        self.iter.next((self.mapper)(cx))
    }
}

#[derive(Debug, Clone)]
pub enum CxIterEither<L, R> {
    Left(L),
    Right(R),
}

impl<C, T, L, R> CxIterator<C> for CxIterEither<L, R>
where
    C: ?Sized,
    L: CxIterator<C, Item = T>,
    R: CxIterator<C, Item = T>,
{
    type Item = T;

    fn next(&mut self, cx: &mut C) -> Option<Self::Item> {
        match self {
            CxIterEither::Left(iter) => iter.next(cx),
            CxIterEither::Right(iter) => iter.next(cx),
        }
    }
}

// === Iterator Adapters === //

pub trait IterIgnoreContextExt: Iterator {
    fn ignore_context(self) -> IgnoreContext<Self>
    where
        Self: Sized,
    {
        IgnoreContext { iter: self }
    }
}

impl<I: ?Sized + Iterator> IterIgnoreContextExt for I {}

#[derive(Debug, Clone, TransparentWrapper)]
#[repr(transparent)]
pub struct IgnoreContext<I: ?Sized> {
    pub iter: I,
}

impl<I> From<I> for IgnoreContext<I> {
    fn from(iter: I) -> Self {
        Self { iter }
    }
}

impl<C, I> CxIterator<C> for IgnoreContext<I>
where
    C: ?Sized,
    I: ?Sized + Iterator,
{
    type Item = I::Item;

    fn next(&mut self, cx: &mut C) -> Option<Self::Item> {
        _ = cx;
        self.iter.next()
    }
}
