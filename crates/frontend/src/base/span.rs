use crate::{
    base::{FileId, FileOffset, LineCol},
    utils::{
        lang::RangeExt,
        salsa::{debug_fmt_salsa_id, with_attached_database_assert, with_attached_database_opt},
    },
};
use balsa::Session;
use salsa::{AsId, Database};
use std::{cmp::Ordering, fmt, range::Range};

const DISJOINT_FILE_ERR: &str = "positions must come from the same file";
const DUMMY_SPAN: &str = "{dummy}";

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
        Session::with_opt_attached(|s| {
            if s.is_none() {
                return f
                    .debug_struct("UndurableFilePos")
                    .field("file", &self.file)
                    .field("pos", &self.pos)
                    .finish();
            };

            f.write_str("[undurable] ")?;
            self.format(f)
        })
    }
}

impl fmt::Display for UndurableFilePos {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.format(f)
    }
}

impl UndurableFilePos {
    pub fn new(file: FileId, pos: FileOffset) -> Self {
        assert!(
            Session::with_attached(|s| file.is_valid_offset_inclusive(s.db(), pos)),
            "malformed offset"
        );

        Self { file, pos }
    }

    pub fn file(self) -> FileId {
        self.file
    }

    pub fn pos(self) -> FileOffset {
        self.pos
    }

    pub fn offset_signed(self, by: isize) -> Self {
        Self::new(
            self.file,
            self.pos
                .index()
                .checked_add_signed(by)
                .map(FileOffset::from)
                .expect("invalid offset"),
        )
    }

    pub fn offset_right(self, by: usize) -> Self {
        self.offset_signed(isize::try_from(by).expect("offset too big"))
    }

    pub fn offset_left(self, by: usize) -> Self {
        self.offset_signed(-isize::try_from(by).expect("offset too big"))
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

    pub fn up_to(self, other: Self) -> PresentUndurableSpan {
        PresentUndurableSpan::new(self, other)
    }

    pub fn line_col(self) -> LineCol {
        Session::with_attached(|s| self.file.segment_info(s.db()).offset_to_loc(self.pos))
    }

    pub fn make_durable(self, stable_owner_id: u64) -> DurableFilePos {
        DurableFilePos::new(stable_owner_id, self)
    }

    fn format(self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|s| {
            write!(
                f,
                "{}:{}",
                self.file.path(s.db()).display(),
                self.line_col()
            )
        })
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

#[derive(Copy, Clone, Hash, Eq, PartialEq, salsa::Supertype)]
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
        debug_fmt_salsa_id(f, "DurableFilePos", self.as_id(), |f, _| {
            self.undurable().format(f)
        })
    }
}

impl DurableFilePos {
    pub fn new(stable_owner_id: u64, undurable: UndurableFilePos) -> Self {
        Session::with_attached(|s| {
            Self(DurableFilePosInner::new(s.db(), stable_owner_id, undurable))
        })
    }

    pub fn undurable(self) -> UndurableFilePos {
        Session::with_attached(|s| self.0.undurable(s.db()))
    }

    pub fn partial_cmp(self, other: Self) -> Option<Ordering> {
        #[salsa::tracked(returns(copy))]
        fn partial_cmp_inner(
            db: &dyn Database,
            lhs: DurableFilePos,
            rhs: DurableFilePos,
        ) -> Option<Ordering> {
            lhs.0.undurable(db).partial_cmp(&rhs.0.undurable(db))
        }

        Session::with_attached(|s| match (self.as_id()).cmp(&other.as_id()) {
            Ordering::Less => partial_cmp_inner(s.db(), self, other),
            Ordering::Greater => partial_cmp_inner(s.db(), other, self).map(|v| v.reverse()),
            Ordering::Equal => Some(Ordering::Equal),
        })
    }

    pub fn assert_cmp(self, other: Self) -> Ordering {
        self.partial_cmp(other).expect(DISJOINT_FILE_ERR)
    }

    pub fn assert_min(self, other: Self) -> Self {
        min_using(self.assert_cmp(other), self, other)
    }

    pub fn assert_max(self, other: Self) -> Self {
        max_using(self.assert_cmp(other), self, other)
    }

    pub fn up_to(self, other: Self) -> PresentDurableSpan {
        PresentDurableSpan::new(self, other)
    }
}

// === UndurableSpan === //

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct UndurableSpan(Option<PresentUndurableSpan>);

impl fmt::Debug for UndurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(present) = self.as_present() else {
                return write!(f, "[undurable] {DUMMY_SPAN}");
            };

            if db.is_none() {
                return f
                    .debug_struct("UndurableSpan")
                    .field("file", &present.file)
                    .field("lo", &present.lo)
                    .field("hi", &present.hi)
                    .finish();
            }

            f.write_str("[undurable] ")?;
            present.format(f)
        })
    }
}

impl fmt::Display for UndurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_assert(|_| match self.as_present() {
            Some(present) => present.format(f),
            None => f.write_str(DUMMY_SPAN),
        })
    }
}

impl From<Option<PresentUndurableSpan>> for UndurableSpan {
    fn from(value: Option<PresentUndurableSpan>) -> Self {
        Self(value)
    }
}

impl From<PresentUndurableSpan> for UndurableSpan {
    fn from(value: PresentUndurableSpan) -> Self {
        Self(Some(value))
    }
}

impl UndurableSpan {
    pub const DUMMY: Self = Self::from_option(None);

    pub const fn present(value: PresentUndurableSpan) -> Self {
        Self(Some(value))
    }

    pub const fn from_option(value: Option<PresentUndurableSpan>) -> Self {
        Self(value)
    }

    pub const fn as_present(self) -> Option<PresentUndurableSpan> {
        self.0
    }

    pub fn unwrap_present(self) -> PresentUndurableSpan {
        self.as_present().unwrap()
    }

    pub fn map_present(self, f: impl FnOnce(PresentUndurableSpan) -> PresentUndurableSpan) -> Self {
        Self::from_option(self.as_present().map(f))
    }

    pub fn map_pair(
        self,
        other: Self,
        f: impl FnOnce(PresentUndurableSpan, PresentUndurableSpan) -> PresentUndurableSpan,
    ) -> Self {
        match (self.as_present(), other.as_present()) {
            (Some(lhs), Some(rhs)) => Self::present(f(lhs, rhs)),
            (_, None) | (None, _) => Self::DUMMY,
        }
    }

    pub fn make_durable(self, stable_owner_id: u64) -> DurableSpan {
        DurableSpan::from_option(self.as_present().map(|v| v.make_durable(stable_owner_id)))
    }

    pub fn erase_span(self) -> Span {
        self.into()
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct PresentUndurableSpan {
    file: FileId,
    lo: FileOffset,
    hi: FileOffset,
}

impl fmt::Debug for PresentUndurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            if db.is_none() {
                return f
                    .debug_struct("PresentUndurableSpan")
                    .field("file", &self.file)
                    .field("lo", &self.lo)
                    .field("hi", &self.hi)
                    .finish();
            }

            f.write_str("[undurable] ")?;
            self.format(f)
        })
    }
}

impl fmt::Display for PresentUndurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_assert(|_| self.format(f))
    }
}

impl PresentUndurableSpan {
    pub fn new_offset_range(file: FileId, range: Range<FileOffset>) -> Self {
        assert!(range.start <= range.end, "malformed span (backwards)");
        assert!(
            Session::with_attached(|s| file.is_valid_offset_inclusive(s.db(), range.end)),
            "malformed span (too big)"
        );

        Self {
            file,
            lo: range.start,
            hi: range.end,
        }
    }

    pub fn new_sized(lo: UndurableFilePos, len: usize) -> Self {
        Self::new_offset_range(lo.file(), (lo.pos()..(lo.pos() + len)).into())
    }

    pub fn new(first: UndurableFilePos, second: UndurableFilePos) -> Self {
        assert!(first.file == second.file, "{DISJOINT_FILE_ERR}");

        let [lo, hi] = sort_pair_using(first.pos.cmp(&second.pos), [first, second]);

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

    pub fn offset_range(self) -> Range<FileOffset> {
        (self.lo..self.hi).into()
    }

    pub fn offset_lo(self) -> FileOffset {
        self.lo
    }

    pub fn offset_hi(self) -> FileOffset {
        self.hi
    }

    pub fn text(self, db: &dyn Database) -> &str {
        &self.file.text(db)[self.offset_range().map(|v| v.index())]
    }

    pub fn make_durable(self, stable_owner_id: u64) -> PresentDurableSpan {
        self.lo()
            .make_durable(stable_owner_id)
            .up_to(self.hi().make_durable(stable_owner_id))
    }

    pub fn erase_span(self) -> Span {
        self.into()
    }

    fn format(self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|s| {
            let segment_info = self.file.segment_info(s.db());

            let path = self.file.path(s.db()).display();
            let lo = segment_info.offset_to_loc(self.lo);
            let hi = segment_info.offset_to_loc(self.hi);

            if lo.line == hi.line {
                write!(
                    f,
                    "{path}:{}:{}-{}",
                    lo.line + 1,
                    lo.column + 1,
                    hi.column + 1
                )
            } else {
                write!(f, "{path}:{lo}-{hi}")
            }
        })
    }
}

// === DurableSpan === //

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct DurableSpan(Option<PresentDurableSpan>);

impl fmt::Debug for DurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(present) = self.as_option() else {
            return f.write_str(DUMMY_SPAN);
        };

        debug_fmt_salsa_id(f, "DurableSpan", present.0.as_id(), |f, _db| {
            present.undurable().format(f)
        })
    }
}

impl From<Option<PresentDurableSpan>> for DurableSpan {
    fn from(value: Option<PresentDurableSpan>) -> Self {
        Self(value)
    }
}

impl From<PresentDurableSpan> for DurableSpan {
    fn from(value: PresentDurableSpan) -> Self {
        Self(Some(value))
    }
}

impl DurableSpan {
    pub const DUMMY: Self = Self::from_option(None);

    pub const fn present(value: PresentDurableSpan) -> Self {
        Self(Some(value))
    }

    pub const fn from_option(value: Option<PresentDurableSpan>) -> Self {
        Self(value)
    }

    pub const fn as_option(self) -> Option<PresentDurableSpan> {
        self.0
    }

    pub fn unwrap_present(self) -> PresentDurableSpan {
        self.as_option().unwrap()
    }

    pub fn map(self, f: impl FnOnce(PresentDurableSpan) -> PresentDurableSpan) -> Self {
        Self::from_option(self.as_option().map(f))
    }

    pub fn map_pair(
        self,
        other: Self,
        f: impl FnOnce(PresentDurableSpan, PresentDurableSpan) -> PresentDurableSpan,
    ) -> Self {
        match (self.as_option(), other.as_option()) {
            (Some(lhs), Some(rhs)) => Self::present(f(lhs, rhs)),
            (_, None) | (None, _) => Self::DUMMY,
        }
    }

    pub fn durable_eq(self, other: Self) -> bool {
        match (self.as_option(), other.as_option()) {
            (None, None) => true,
            (None, _) | (_, None) => false,
            (Some(lhs), Some(rhs)) => lhs.durable_eq(rhs),
        }
    }

    pub fn undurable(self) -> UndurableSpan {
        UndurableSpan::from_option(self.as_option().map(|v| v.undurable()))
    }

    pub fn erase_span(self) -> Span {
        self.into()
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq, salsa::Supertype)]
pub struct PresentDurableSpan(DurableSpanIntern);

#[salsa::interned(no_lifetime)]
struct DurableSpanIntern {
    #[returns(copy)]
    lo_hi: [DurableFilePos; 2],
}

impl fmt::Debug for PresentDurableSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_fmt_salsa_id(f, "PresentDurableSpan", self.as_id(), |f, _db| {
            self.undurable().format(f)
        })
    }
}

impl PresentDurableSpan {
    pub fn new(first: DurableFilePos, second: DurableFilePos) -> Self {
        let [lo, hi] = sort_pair_using(first.assert_cmp(second), [first, second]);

        Session::with_attached(|s| Self(DurableSpanIntern::new(s.db(), [lo, hi])))
    }

    pub fn lo_hi(self) -> [DurableFilePos; 2] {
        Session::with_attached(|s| self.0.lo_hi(s.db()))
    }

    pub fn lo(self) -> DurableFilePos {
        let [lo, _] = self.lo_hi();
        lo
    }

    pub fn hi(self) -> DurableFilePos {
        let [_, hi] = self.lo_hi();
        hi
    }

    pub fn undurable(self) -> PresentUndurableSpan {
        let [lo, hi] = self.lo_hi();

        let lo = lo.undurable();
        let hi = hi.undurable();

        PresentUndurableSpan {
            file: lo.file(),
            lo: lo.pos,
            hi: hi.pos,
        }
    }

    pub fn durable_eq(self, other: Self) -> bool {
        let [lhs_lo, lhs_hi] = self.lo_hi();
        let [rhs_lo, rhs_hi] = other.lo_hi();

        if lhs_lo.partial_cmp(rhs_lo) != Some(Ordering::Equal) {
            return false;
        }

        if lhs_hi.partial_cmp(rhs_hi) != Some(Ordering::Equal) {
            return false;
        }

        true
    }

    pub fn erase_span(self) -> Span {
        self.into()
    }
}

// === Span === //

pub trait HasSpan {
    fn span(&self) -> Span;
}

pub trait EnsureDurable {
    #[must_use]
    fn ensure_durable(self, stable_owner_id: u64) -> Self;
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub enum Span {
    Undurable(PresentUndurableSpan),
    Durable(PresentDurableSpan),
    Dummy,
}

impl From<UndurableSpan> for Span {
    fn from(value: UndurableSpan) -> Self {
        match value.as_present() {
            Some(present) => Self::Undurable(present),
            None => Self::Dummy,
        }
    }
}

impl From<DurableSpan> for Span {
    fn from(value: DurableSpan) -> Self {
        match value.as_option() {
            Some(present) => Self::Durable(present),
            None => Self::Dummy,
        }
    }
}

impl From<PresentUndurableSpan> for Span {
    fn from(value: PresentUndurableSpan) -> Self {
        Self::Undurable(value)
    }
}

impl From<PresentDurableSpan> for Span {
    fn from(value: PresentDurableSpan) -> Self {
        Self::Durable(value)
    }
}

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undurable(span) => span.fmt(f),
            Self::Durable(span) => span.fmt(f),
            Self::Dummy => f.write_str(DUMMY_SPAN),
        }
    }
}

impl Span {
    pub const DUMMY: Self = Self::Dummy;

    pub fn undurable(self) -> UndurableSpan {
        match self {
            Span::Undurable(undurable) => UndurableSpan::present(undurable),
            Span::Durable(durable) => UndurableSpan::present(durable.undurable()),
            Span::Dummy => UndurableSpan::DUMMY,
        }
    }

    pub fn durable(self, stable_owner_id: u64) -> DurableSpan {
        match self {
            Span::Undurable(undurable) => {
                DurableSpan::present(undurable.make_durable(stable_owner_id))
            }
            Span::Durable(durable) => DurableSpan::present(durable),
            Span::Dummy => DurableSpan::DUMMY,
        }
    }

    pub fn durable_eq(self, other: Self) -> bool {
        match (self, other) {
            (Span::Dummy, Span::Dummy) => true,
            (Span::Dummy, _) | (_, Span::Dummy) => false,
            (Span::Undurable(_), _) | (_, Span::Undurable(_)) => {
                self.undurable() == other.undurable()
            }
            (Span::Durable(lhs), Span::Durable(rhs)) => lhs.durable_eq(rhs),
        }
    }

    pub fn is_dummy(self) -> bool {
        matches!(self, Self::Dummy)
    }

    pub fn fallback_if_dummy(self, other: Self) -> Self {
        if self.is_dummy() { other } else { self }
    }
}

impl EnsureDurable for Span {
    fn ensure_durable(self, stable_owner_id: u64) -> Self {
        self.durable(stable_owner_id).erase_span()
    }
}

// === Operations === //

macro_rules! impl_shrinkers {
    ($($name:ident),*$(,)?) => {$(
        impl $name {
            pub fn shrink_to_lo(self) -> Self {
                Self::new(self.lo(), self.lo())
            }

            pub fn shrink_to_hi(self) -> Self {
                Self::new(self.hi(), self.hi())
            }
        }
    )*};
}

impl_shrinkers!(PresentUndurableSpan, PresentDurableSpan);

impl UndurableSpan {
    pub fn shrink_to_lo(self) -> Self {
        self.map_present(|v| v.shrink_to_lo())
    }

    pub fn shrink_to_hi(self) -> Self {
        self.map_present(|v| v.shrink_to_hi())
    }
}

impl DurableSpan {
    pub fn shrink_to_lo(self) -> Self {
        self.map(|v| v.shrink_to_lo())
    }

    pub fn shrink_to_hi(self) -> Self {
        self.map(|v| v.shrink_to_hi())
    }
}

impl Span {
    pub fn shrink_to_lo(self) -> Self {
        match self {
            Span::Undurable(span) => span.shrink_to_lo().into(),
            Span::Durable(span) => span.shrink_to_lo().into(),
            Span::Dummy => Span::Dummy,
        }
    }

    pub fn shrink_to_hi(self) -> Self {
        match self {
            Span::Undurable(span) => span.shrink_to_hi().into(),
            Span::Durable(span) => span.shrink_to_hi().into(),
            Span::Dummy => Span::Dummy,
        }
    }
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
        impl PresentUndurableSpan {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, other: Self) -> Self {
                    let $lhs_lo = || self.lo();
                    let $lhs_hi = || self.hi();
                    let $rhs_lo = || other.lo();
                    let $rhs_hi = || other.hi();

                    let (lo, hi) = $to;

                    Self::new(lo, hi)
                }
            )*
        }

        impl UndurableSpan {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, other: Self) -> Self {
                    self.map_pair(other, |lhs, rhs| lhs.$name(rhs))
                }
            )*
        }

        impl PresentDurableSpan {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, other: Self) -> Self {
                    let $lhs_lo = || self.lo();
                    let $lhs_hi = || self.hi();
                    let $rhs_lo = || other.lo();
                    let $rhs_hi = || other.hi();

                    let (lo, hi) = $to;

                    Self::new(lo, hi)
                }
            )*
        }

        impl DurableSpan {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, other: Self) -> Self {
                    self.map_pair(other, |lhs, rhs| lhs.$name(rhs))
                }
            )*
        }

        impl Span {
            $(
                $(#[$($attr)*])*
                #[allow(unused)]
                pub fn $name(self, other: Self) -> Self {
                    match (self, other) {
                        (Self::Undurable(lhs), Self::Undurable(rhs)) => lhs.$name(rhs).into(),
                        (Self::Durable(lhs), Self::Durable(rhs)) => lhs.$name(rhs).into(),
                        _ => self.undurable().to(other.undurable()).into(),
                    }
                }
            )*
        }
    };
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

macro_rules! impl_unary_ops {
    ($(
        $(#[$($attr:tt)*])*
        $vis:vis fn $name:ident($me:ident, $($arg:ident: $ty:ty),*$(,)?) -> Self {
            $($body:tt)*
        }
    )*) => {$(
        impl PresentUndurableSpan {
            $(#[$($attr)*])*
            $vis fn $name(self, $($arg: $ty),*) -> Self {
                #[allow(unused)]
                let $me = self;

                $($body)*
            }
        }

        impl UndurableSpan {
            $(#[$($attr)*])*
            $vis fn $name(self, $($arg: $ty),*) -> Self {
                self.map_present(|v| v.$name($($arg),*))
            }
        }

        impl PresentDurableSpan {
            $(#[$($attr)*])*
            $vis fn $name(self, $($arg: $ty),*) -> Self {
                #[salsa::tracked(returns(copy))]
                fn run(db: &dyn Database, me: DurableSpanIntern, $($arg: $ty),*) -> PresentDurableSpan {
                    Session::acquire(db, |_| {
                        PresentDurableSpan(me).undurable().$name($($arg),*).make_durable(0)
                    })
                }

                Session::with_attached(|s| run(s.db(), self.0, $($arg),*))
            }
        }

        impl DurableSpan {
            $(#[$($attr)*])*
            $vis fn $name(self, $($arg: $ty),*) -> Self {
                self.map(|v| v.$name($($arg),*))
            }
        }

        impl Span {
            $(#[$($attr)*])*
            $vis fn $name(self, $($arg: $ty),*) -> Self {
                match self {
                    Self::Undurable(v) => Self::Undurable(v.$name($($arg),*)),
                    Self::Durable(v) => Self::Durable(v.$name($($arg),*)),
                    Self::Dummy => Self::Dummy,
                }
            }
        }
    )*};
}

impl_unary_ops! {
    pub fn truncate_left(this, len: usize) -> Self {
        Self {
            file: this.file,
            lo: this.lo,
            hi: (this.lo + len).min(this.hi),
        }
    }

    pub fn relative_to_lo(this, offset: usize, len: usize) -> Self {
        Self::new_sized(this.lo().offset_right(offset), len)
    }

    pub fn relative_to_hi(this, offset: usize, len: usize) -> Self {
        Self::new_sized(this.hi().offset_left(offset + len), len)
    }
}
