use crate::{
    base::{FileId, FileOffset, LineCol},
    utils::salsa::{debug_fmt_salsa_id, with_attached_database_assert, with_attached_database_opt},
};
use balsa::Session;
use salsa::Database;
use std::{cmp::Ordering, fmt, range::RangeInclusive};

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

// === FilePos === //

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct UndurableFilePos {
    file: FileId,
    pos: FileOffset,
}

impl fmt::Debug for UndurableFilePos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return f
                    .debug_struct("UndurableFilePos")
                    .field("file", &self.file)
                    .field("pos", &self.pos)
                    .finish();
            };

            f.write_str("[undurable] ")?;
            self.format(f, db)
        })
    }
}

impl fmt::Display for UndurableFilePos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_assert(|db| self.format(f, db))
    }
}

impl UndurableFilePos {
    pub fn new(file: FileId, pos: FileOffset) -> Self {
        Self { file, pos }
    }

    pub fn file(self) -> FileId {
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

    pub fn up_to(self, other: Self) -> UndurableSpan {
        UndurableSpan::new(self, other)
    }

    pub fn up_to_unchecked(self, other: Self) -> UndurableSpan {
        UndurableSpan::new_unchecked(self, other)
    }

    pub fn line_col(self, db: &dyn Database) -> LineCol {
        self.file.segment_info(db).offset_to_loc(self.pos)
    }

    pub fn make_durable(self, db: &dyn Database, stable_owner_id: u64) -> DurableFilePos {
        DurableFilePos::new(db, stable_owner_id, self)
    }

    pub fn format(self, f: &mut fmt::Formatter<'_>, db: &dyn Database) -> fmt::Result {
        write!(f, "{}:{}", self.file.path(db).display(), self.line_col(db))
    }
}

impl PartialOrd for UndurableFilePos {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        if self.file != other.file {
            return None;
        }

        Some(self.pos.cmp(&other.pos))
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct DurableFilePos(DurableFilePosInner);

#[salsa::tracked(no_lifetime)]
struct DurableFilePosInner {
    #[returns(copy)]
    stable_owner_id: u64,

    #[tracked]
    #[returns(copy)]
    undurable: UndurableFilePos,
}

impl fmt::Debug for DurableFilePos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_fmt_salsa_id(f, "DurableFilePos", self.0.0, |f, db| {
            self.undurable(db).format(f, db)
        })
    }
}

impl DurableFilePos {
    pub fn new(db: &dyn Database, stable_owner_id: u64, undurable: UndurableFilePos) -> Self {
        Self(DurableFilePosInner::new(db, stable_owner_id, undurable))
    }

    pub fn undurable(self, db: &dyn Database) -> UndurableFilePos {
        self.0.undurable(db)
    }

    pub fn partial_cmp(self, db: &dyn Database, other: Self) -> Option<Ordering> {
        #[salsa::tracked(returns(copy))]
        fn partial_cmp_inner(
            db: &dyn Database,
            lhs: DurableFilePos,
            rhs: DurableFilePos,
        ) -> Option<Ordering> {
            lhs.undurable(db).partial_cmp(&rhs.undurable(db))
        }

        match (self.0.0).cmp(&other.0.0) {
            Ordering::Less => partial_cmp_inner(db, self, other),
            Ordering::Greater => partial_cmp_inner(db, other, self).map(|v| v.reverse()),
            Ordering::Equal => Some(Ordering::Equal),
        }
    }

    pub fn assert_cmp(self, db: &dyn Database, other: Self) -> Ordering {
        self.partial_cmp(db, other).expect(DISJOINT_FILE_ERR)
    }

    pub fn assert_min(self, db: &dyn Database, other: Self) -> Self {
        min_using(self.assert_cmp(db, other), self, other)
    }

    pub fn assert_max(self, db: &dyn Database, other: Self) -> Self {
        max_using(self.assert_cmp(db, other), self, other)
    }

    pub fn up_to(self, db: &dyn Database, other: Self) -> DurableSpan {
        DurableSpan::new(db, self, other)
    }

    pub fn up_to_unchecked(self, db: &dyn Database, other: Self) -> DurableSpan {
        DurableSpan::new_unchecked(db, self, other)
    }
}

// === Span === //

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct UndurableSpan {
    file: FileId,
    lo: FileOffset,
    hi: FileOffset,
}

impl fmt::Debug for UndurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return f
                    .debug_struct("UndurableSpan")
                    .field("file", &self.file)
                    .field("lo", &self.lo)
                    .field("hi", &self.hi)
                    .finish();
            };

            f.write_str("[undurable] ")?;
            self.format(f, db)
        })
    }
}

impl fmt::Display for UndurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_assert(|db| self.format(f, db))
    }
}

impl UndurableSpan {
    pub fn new_offset_range(file: FileId, range: RangeInclusive<FileOffset>) -> Self {
        debug_assert!(range.start <= range.last, "malformed span");

        Self {
            file,
            lo: range.start,
            hi: range.last,
        }
    }

    pub fn new(first: UndurableFilePos, second: UndurableFilePos) -> Self {
        assert!(first.file == second.file, "{DISJOINT_FILE_ERR}");

        let [lo, hi] = sort_pair_using(first.pos.cmp(&second.pos), [first, second]);

        Self::new_unchecked(lo, hi)
    }

    pub fn new_unchecked(lo: UndurableFilePos, hi: UndurableFilePos) -> Self {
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

    pub fn file(self) -> FileId {
        self.file
    }

    pub fn lo_hi(self) -> [UndurableFilePos; 2] {
        [self.lo(), self.hi()]
    }

    pub fn lo(self) -> UndurableFilePos {
        UndurableFilePos {
            file: self.file,
            pos: self.lo,
        }
    }

    pub fn hi(self) -> UndurableFilePos {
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

    pub fn make_durable(self, db: &dyn Database, stable_owner_id: u64) -> DurableSpan {
        self.lo()
            .make_durable(db, stable_owner_id)
            .up_to_unchecked(db, self.hi().make_durable(db, stable_owner_id))
    }

    pub fn format(self, f: &mut fmt::Formatter<'_>, db: &dyn Database) -> fmt::Result {
        let segment_info = self.file.segment_info(db);

        write!(
            f,
            "{}:{}-{}",
            self.file.path(db).display(),
            segment_info.offset_to_loc(self.lo),
            segment_info.offset_to_loc(self.hi),
        )
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct DurableSpan(DurableSpanInner);

#[salsa::interned(no_lifetime)]
struct DurableSpanInner {
    #[returns(copy)]
    lo_hi: [DurableFilePos; 2],
}

impl fmt::Debug for DurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_fmt_salsa_id(f, "DurableSpan", self.0.0, |f, db| {
            self.undurable(db).format(f, db)
        })
    }
}

impl DurableSpan {
    pub fn new(db: &dyn Database, first: DurableFilePos, second: DurableFilePos) -> Self {
        let [lo, hi] = sort_pair_using(first.assert_cmp(db, second), [first, second]);

        Self::new_unchecked(db, lo, hi)
    }

    pub fn new_unchecked(db: &dyn Database, lo: DurableFilePos, hi: DurableFilePos) -> Self {
        debug_assert!(
            matches!(
                lo.partial_cmp(db, hi),
                Some(Ordering::Less | Ordering::Equal),
            ),
            "malformed span"
        );

        Self(DurableSpanInner::new(db, [lo, hi]))
    }

    pub fn lo_hi(self, db: &dyn Database) -> [DurableFilePos; 2] {
        self.0.lo_hi(db)
    }

    pub fn lo(self, db: &dyn Database) -> DurableFilePos {
        let [lo, _] = self.lo_hi(db);
        lo
    }

    pub fn hi(self, db: &dyn Database) -> DurableFilePos {
        let [_, hi] = self.lo_hi(db);
        hi
    }

    pub fn undurable(self, db: &dyn Database) -> UndurableSpan {
        let [lo, hi] = self.lo_hi(db);

        let lo = lo.undurable(db);
        let hi = hi.undurable(db);

        UndurableSpan {
            file: lo.file(),
            lo: lo.pos,
            hi: hi.pos,
        }
    }

    pub fn eq(self, db: &dyn Database, other: Self) -> bool {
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
}

pub trait HasSpan {
    fn span(&self, s: &Session) -> Span;
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub enum Span {
    Undurable(UndurableSpan),
    Durable(DurableSpan),
}

impl From<UndurableSpan> for Span {
    fn from(value: UndurableSpan) -> Self {
        Self::Undurable(value)
    }
}

impl From<DurableSpan> for Span {
    fn from(value: DurableSpan) -> Self {
        Self::Durable(value)
    }
}

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undurable(span) => span.fmt(f),
            Self::Durable(span) => span.fmt(f),
        }
    }
}

impl Span {
    pub fn dummy(db: &dyn Database) -> Self {
        todo!()
    }

    pub fn undurable(self, db: &dyn Database) -> UndurableSpan {
        match self {
            Span::Undurable(undurable) => undurable,
            Span::Durable(durable) => durable.undurable(db),
        }
    }

    pub fn durable(self, db: &dyn Database, stable_owner_id: u64) -> DurableSpan {
        match self {
            Span::Undurable(undurable) => undurable.make_durable(db, stable_owner_id),
            Span::Durable(durable) => durable,
        }
    }

    pub fn eq(self, db: &dyn Database, other: Self) -> bool {
        match (self, other) {
            (Span::Undurable(_), _) | (_, Span::Undurable(_)) => {
                self.undurable(db) == other.undurable(db)
            }
            (Span::Durable(lhs), Span::Durable(rhs)) => lhs.eq(db, rhs),
        }
    }

    pub fn fallback_if_dummy(self, db: &dyn Database, other: Self) -> Self {
        todo!()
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
        impl UndurableSpan {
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

        impl DurableSpan {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, db: &dyn Database) -> Self {
                    let $lhs_lo = || self.lo(db);
                    let $lhs_hi = || self.hi(db);

                    let to = $to;

                    Self::new_unchecked(db, to, to)
                }
            )*
        }

        impl Span {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, db: &dyn Database) -> Self {
                    match self {
                        Self::Undurable(value) => value.$name().into(),
                        Self::Durable(value) => value.$name(db).into(),
                    }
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
        impl UndurableSpan {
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

        impl DurableSpan {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, db: &dyn Database, other: Self) -> Self {
                    let $lhs_lo = || self.lo(db);
                    let $lhs_hi = || self.hi(db);
                    let $rhs_lo = || other.lo(db);
                    let $rhs_hi = || other.hi(db);

                    let (lo, hi) = $to;

                    Self::new_unchecked(db, lo, hi)
                }
            )*
        }

        impl Span {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, db: &dyn Database, other: Self) -> Self {
                    match (self, other) {
                        (Self::Undurable(lhs), Self::Undurable(rhs)) => lhs.$name(rhs).into(),
                        (Self::Durable(lhs), Self::Durable(rhs)) => lhs.$name(db, rhs).into(),
                        _ => self.undurable(db).to(other.undurable(db)).into(),
                    }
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
