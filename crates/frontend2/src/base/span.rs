use salsa::{Database, SalsaValue};
use std::{cmp::Ordering, path::PathBuf, range::Range};

// === FileId === //

#[salsa::tracked]
pub struct FileId<'db> {
    pub path: PathBuf,
    #[tracked]
    pub contents: String,
}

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
    pos: u32,
}

impl<'db> UndurableFilePos<'db> {
    pub fn new(file: FileId<'db>, byte_pos: usize) -> Self {
        Self {
            file,
            pos: u32::try_from(byte_pos).expect("file too big"),
        }
    }

    pub fn file(self) -> FileId<'db> {
        self.file
    }

    pub fn byte_pos(self) -> usize {
        self.pos as usize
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
}

// === Span === //

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct UndurableSpan<'db> {
    file: FileId<'db>,
    lo: u32,
    hi: u32,
}

impl<'db> UndurableSpan<'db> {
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
            hi: (self.lo + len as u32).min(self.hi),
        }
    }

    pub fn interpret_byte_range(self) -> Range<usize> {
        ((self.lo as usize)..(self.hi as usize)).into()
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct DurableSpan<'db>(DurableSpanInner<'db>);

#[salsa::interned]
struct DurableSpanInner<'db> {
    #[returns(copy)]
    lo_hi: [DurableFilePos<'db>; 2],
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
