use crate::{
    base::{FileId, FileOffset, LineCol},
    utils::salsa::{with_attached_database_assert, with_attached_database_opt},
};
use salsa::{Database, SalsaValue};
use std::{cmp::Ordering, fmt, range::RangeInclusive};

// === FilePos === //

const DISJOINT_FILE_ERR: &str = "positions must come from the same file";

fn min_using<T>(ord: Ordering, lhs: T, rhs: T) -> T {
    match ord {
        Ordering::Less | Ordering::Equal => lhs,
        Ordering::Greater => rhs,
    }
}

fn max_using<T>(ord: Ordering, lhs: T, rhs: T) -> T {
    match ord {
        Ordering::Less => rhs,
        Ordering::Equal | Ordering::Greater => lhs,
    }
}

#[must_use]
fn sort_pair_using<T>(ord: Ordering, pair: [T; 2]) -> [T; 2] {
    let [first, second] = pair;

    match ord {
        Ordering::Less | Ordering::Equal => [first, second],
        Ordering::Greater => [second, first],
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct UndurableFilePos<'db> {
    file: FileId<'db>,
    pos: FileOffset,
}

impl fmt::Debug for UndurableFilePos<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return f
                    .debug_struct("FilePos")
                    .field("file", &self.file)
                    .field("pos", &self.pos)
                    .finish();
            };

            write!(f, "{}:{}", self.file.path(db).display(), self.line_col(db))
        })
    }
}

impl fmt::Display for UndurableFilePos<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_assert(|db| {
            write!(f, "{}:{}", self.file.path(db).display(), self.line_col(db))
        })
    }
}

impl<'db> UndurableFilePos<'db> {
    pub fn new(file: FileId<'db>, pos: FileOffset) -> Self {
        Self { file, pos }
    }

    pub fn file(self) -> FileId<'db> {
        self.file
    }

    pub fn pos(self) -> FileOffset {
        self.pos
    }

    pub fn assert_cmp(self, other: Self) -> Ordering {
        self.partial_cmp(&other).expect(DISJOINT_FILE_ERR)
    }

    pub fn assert_min(self, other: Self) -> Self {
        min_using(self.assert_cmp(other), self, other)
    }

    pub fn assert_max(self, other: Self) -> Self {
        max_using(self.assert_cmp(other), self, other)
    }

    pub fn up_to(self, other: Self) -> UndurableSpan<'db> {
        UndurableSpan::new(self, other)
    }

    pub fn up_to_unchecked(self, other: Self) -> UndurableSpan<'db> {
        UndurableSpan::new_unchecked(self, other)
    }

    pub fn line_col(self, db: &'db dyn Database) -> LineCol {
        self.file.segment_info(db).offset_to_loc(self.pos)
    }

    pub fn make_durable(self, db: &'db dyn Database, stable_owner_id: u64) -> DurableFilePos<'db> {
        DurableFilePos::new(db, stable_owner_id, self)
    }
}

impl<'db> PartialOrd for UndurableFilePos<'db> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        if self.file != other.file {
            return None;
        }

        Some(self.pos.cmp(&other.pos))
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct DurableFilePos<'db>(DurableFilePosInner<'db>);

#[salsa::tracked]
struct DurableFilePosInner<'db> {
    #[returns(copy)]
    stable_owner_id: u64,

    #[tracked]
    #[returns(copy)]
    undurable: UndurableFilePos<'db>,
}

impl fmt::Debug for DurableFilePos<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return f
                    .debug_struct("FilePos")
                    .field("[salsa id]", &self.0.0)
                    .finish_non_exhaustive();
            };

            self.undurable(db).fmt(f)
        })
    }
}

impl<'db> DurableFilePos<'db> {
    pub fn new(
        db: &'db dyn Database,
        stable_owner_id: u64,
        undurable: UndurableFilePos<'db>,
    ) -> Self {
        Self(DurableFilePosInner::new(db, stable_owner_id, undurable))
    }

    pub fn undurable(self, db: &'db dyn Database) -> UndurableFilePos<'db> {
        self.0.undurable(db)
    }

    pub fn partial_cmp(self, db: &dyn Database, other: Self) -> Option<Ordering> {
        #[salsa::tracked(returns(copy))]
        fn partial_cmp_inner<'db>(
            db: &'db dyn Database,
            lhs: DurableFilePos<'db>,
            rhs: DurableFilePos<'db>,
        ) -> Option<Ordering> {
            lhs.undurable(db).partial_cmp(&rhs.undurable(db))
        }

        match (self.0.0).cmp(&other.0.0) {
            Ordering::Less => partial_cmp_inner(db, self, other),
            Ordering::Greater => partial_cmp_inner(db, other, self).map(|v| v.reverse()),
            Ordering::Equal => Some(Ordering::Equal),
        }
    }

    pub fn assert_cmp(self, db: &'db dyn Database, other: Self) -> Ordering {
        self.partial_cmp(db, other).expect(DISJOINT_FILE_ERR)
    }

    pub fn assert_min(self, db: &'db dyn Database, other: Self) -> Self {
        min_using(self.assert_cmp(db, other), self, other)
    }

    pub fn assert_max(self, db: &'db dyn Database, other: Self) -> Self {
        max_using(self.assert_cmp(db, other), self, other)
    }

    pub fn up_to(self, db: &'db dyn Database, other: Self) -> DurableSpan<'db> {
        DurableSpan::new(db, self, other)
    }

    pub fn up_to_unchecked(self, db: &'db dyn Database, other: Self) -> DurableSpan<'db> {
        DurableSpan::new_unchecked(db, self, other)
    }
}

// === Span === //

pub trait HasUndurableSpan<'db> {
    fn span(&self) -> UndurableSpan<'db>;
}

pub trait HasDurableSpan<'db> {
    fn span(&self) -> DurableSpan<'db>;
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct UndurableSpan<'db> {
    file: FileId<'db>,
    lo: FileOffset,
    hi: FileOffset,
}

impl fmt::Debug for UndurableSpan<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return f
                    .debug_struct("Span")
                    .field("file", &self.file)
                    .field("lo", &self.lo)
                    .field("hi", &self.hi)
                    .finish();
            };

            let segment_info = self.file.segment_info(db);

            write!(
                f,
                "{}:{}-{}",
                self.file.path(db).display(),
                segment_info.offset_to_loc(self.lo),
                segment_info.offset_to_loc(self.hi),
            )
        })
    }
}

impl<'db> UndurableSpan<'db> {
    pub fn new_offset_range(file: FileId<'db>, range: RangeInclusive<FileOffset>) -> Self {
        debug_assert!(range.start <= range.last, "malformed span");

        Self {
            file,
            lo: range.start,
            hi: range.last,
        }
    }

    pub fn new(first: UndurableFilePos<'db>, second: UndurableFilePos<'db>) -> Self {
        assert!(first.file == second.file, "{DISJOINT_FILE_ERR}");

        let [lo, hi] = sort_pair_using(first.pos.cmp(&second.pos), [first, second]);

        Self::new_unchecked(lo, hi)
    }

    pub fn new_unchecked(lo: UndurableFilePos<'db>, hi: UndurableFilePos<'db>) -> Self {
        debug_assert!(
            matches!(lo.partial_cmp(&hi), Some(Ordering::Less | Ordering::Equal)),
            "malformed span"
        );

        Self {
            file: lo.file,
            lo: lo.pos,
            hi: hi.pos,
        }
    }

    pub fn file(self) -> FileId<'db> {
        self.file
    }

    pub fn lo_hi(self) -> [UndurableFilePos<'db>; 2] {
        [self.lo(), self.hi()]
    }

    pub fn lo(self) -> UndurableFilePos<'db> {
        UndurableFilePos {
            file: self.file,
            pos: self.lo,
        }
    }

    pub fn hi(self) -> UndurableFilePos<'db> {
        UndurableFilePos {
            file: self.file,
            pos: self.hi,
        }
    }

    pub fn truncate_left(self, len: usize) -> Self {
        Self {
            file: self.file,
            lo: self.lo,
            hi: (self.lo + len).min(self.hi),
        }
    }

    pub fn offset_range(self) -> RangeInclusive<FileOffset> {
        (self.lo..=self.hi).into()
    }

    pub fn offset_lo(self) -> FileOffset {
        self.lo
    }

    pub fn offset_hi(self) -> FileOffset {
        self.hi
    }

    pub fn make_durable(self, db: &'db dyn Database, stable_owner_id: u64) -> DurableSpan<'db> {
        self.lo()
            .make_durable(db, stable_owner_id)
            .up_to_unchecked(db, self.hi().make_durable(db, stable_owner_id))
    }
}

#[derive(Copy, Clone)]
pub struct DurableSpan<'db>(DurableSpanInner<'db>);

#[salsa::interned]
struct DurableSpanInner<'db> {
    #[returns(copy)]
    lo_hi: [DurableFilePos<'db>; 2],
}

impl fmt::Debug for DurableSpan<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return f
                    .debug_struct("Span")
                    .field("[salsa id]", &self.0.0)
                    .finish_non_exhaustive();
            };

            self.undurable(db).fmt(f)
        })
    }
}

impl<'db> DurableSpan<'db> {
    pub fn new(
        db: &'db dyn Database,
        first: DurableFilePos<'db>,
        second: DurableFilePos<'db>,
    ) -> Self {
        let [lo, hi] = sort_pair_using(first.assert_cmp(db, second), [first, second]);

        Self::new_unchecked(db, lo, hi)
    }

    pub fn new_unchecked(
        db: &'db dyn Database,
        lo: DurableFilePos<'db>,
        hi: DurableFilePos<'db>,
    ) -> Self {
        debug_assert!(
            matches!(
                lo.partial_cmp(db, hi),
                Some(Ordering::Less | Ordering::Equal),
            ),
            "malformed span"
        );

        Self(DurableSpanInner::new(db, [lo, hi]))
    }

    pub fn lo_hi(self, db: &'db dyn Database) -> [DurableFilePos<'db>; 2] {
        self.0.lo_hi(db)
    }

    pub fn lo(self, db: &'db dyn Database) -> DurableFilePos<'db> {
        let [lo, _] = self.lo_hi(db);
        lo
    }

    pub fn hi(self, db: &'db dyn Database) -> DurableFilePos<'db> {
        let [_, hi] = self.lo_hi(db);
        hi
    }

    pub fn undurable(self, db: &'db dyn Database) -> UndurableSpan<'db> {
        let [lo, hi] = self.lo_hi(db);

        let lo = lo.undurable(db);
        let hi = hi.undurable(db);

        UndurableSpan {
            file: lo.file(),
            lo: lo.pos,
            hi: hi.pos,
        }
    }

    pub fn eq(self, db: &'db dyn Database, other: Self) -> bool {
        let [lhs_lo, lhs_hi] = self.lo_hi(db);
        let [rhs_lo, rhs_hi] = other.lo_hi(db);

        if lhs_lo.partial_cmp(db, rhs_lo) != Some(Ordering::Equal) {
            return false;
        }

        if lhs_hi.partial_cmp(db, rhs_hi) != Some(Ordering::Equal) {
            return false;
        }

        true
    }

    pub fn to_hashable(self) -> DurableSpanHashable<'db> {
        DurableSpanHashable(self.0)
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct DurableSpanHashable<'db>(DurableSpanInner<'db>);

impl<'db> DurableSpanHashable<'db> {
    pub fn unwrap(self) -> DurableSpan<'db> {
        DurableSpan(self.0)
    }
}

macro_rules! impl_shrinkers {
    (
        lhs_lo = $lhs_lo:ident;
        lhs_hi = $lhs_hi:ident;

        $(
            $(#[$($attr:tt)*])*
            fn $name:ident = $to:expr;
        )*
    ) => {
        impl<'db> UndurableSpan<'db> {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self) -> Self {
                    let $lhs_lo = || self.lo();
                    let $lhs_hi = || self.hi();

                    let to = $to;

                    Self::new_unchecked(to, to)
                }
            )*
        }

        impl<'db> DurableSpan<'db> {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, db: &'db dyn Database) -> Self {
                    let $lhs_lo = || self.lo(db);
                    let $lhs_hi = || self.hi(db);

                    let to = $to;

                    Self::new_unchecked(db, to, to)
                }
            )*
        }
    };
}

macro_rules! impl_joiners {
    (
        lhs_lo = $lhs_lo:ident;
        lhs_hi = $lhs_hi:ident;
        rhs_lo = $rhs_lo:ident;
        rhs_hi = $rhs_hi:ident;

        $(
            $(#[$($attr:tt)*])*
            fn $name:ident = $to:expr;
        )*
    ) => {
        impl<'db> UndurableSpan<'db> {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, other: Self) -> Self {
                    let $lhs_lo = || self.lo();
                    let $lhs_hi = || self.hi();
                    let $rhs_lo = || other.lo();
                    let $rhs_hi = || other.hi();

                    let (lo, hi) = $to;

                    Self::new_unchecked(lo, hi)
                }
            )*
        }

        impl<'db> DurableSpan<'db> {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, db: &'db dyn Database, other: Self) -> Self {
                    let $lhs_lo = || self.lo(db);
                    let $lhs_hi = || self.hi(db);
                    let $rhs_lo = || other.lo(db);
                    let $rhs_hi = || other.hi(db);

                    let (lo, hi) = $to;

                    Self::new_unchecked(db, lo, hi)
                }
            )*
        }
    };
}

impl_shrinkers! {
    lhs_lo = lhs_lo;
    lhs_hi = lhs_hi;

    fn shrink_to_lo = lhs_lo();
    fn shrink_to_hi = lhs_hi();
}

impl_joiners! {
    lhs_lo = lhs_lo;
    lhs_hi = lhs_hi;
    rhs_lo = rhs_lo;
    rhs_hi = rhs_hi;

    fn to = (lhs_lo(), rhs_hi());
    fn between = (lhs_hi(), rhs_lo());
    fn until = (lhs_lo(), rhs_hi());
}
