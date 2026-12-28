use std::{array, iter};

// === iter_two_or_more === //

pub type TwoOrMoreIter<I> = iter::Chain<array::IntoIter<<I as Iterator>::Item, 2>, I>;

pub enum IterCount<I: Iterator> {
    None,
    One(I::Item),
    TwoOrMore(TwoOrMoreIter<I>),
}

pub fn iter_two_or_more<I: Iterator>(iter: impl IntoIterator<IntoIter = I>) -> IterCount<I> {
    let mut iter = iter.into_iter();

    let Some(first) = iter.next() else {
        return IterCount::None;
    };

    let Some(second) = iter.next() else {
        return IterCount::One(first);
    };

    IterCount::TwoOrMore([first, second].into_iter().chain(iter))
}

// === IterEither === //

#[derive(Debug, Clone)]
pub enum IterEither<L, R> {
    Left(L),
    Right(R),
}

impl<T, L, R> ExactSizeIterator for IterEither<L, R>
where
    L: ExactSizeIterator<Item = T>,
    R: ExactSizeIterator<Item = T>,
{
}

impl<T, L, R> Iterator for IterEither<L, R>
where
    L: Iterator<Item = T>,
    R: Iterator<Item = T>,
{
    type Item = T;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            IterEither::Left(v) => v.next(),
            IterEither::Right(v) => v.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            IterEither::Left(v) => v.size_hint(),
            IterEither::Right(v) => v.size_hint(),
        }
    }
}
