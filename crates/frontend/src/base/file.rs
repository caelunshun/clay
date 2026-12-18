use crate::{
    base::{PresentDurableSpan, PresentUndurableSpan, UndurableFilePos},
    utils::salsa::{with_attached_database_assert, with_attached_database_opt},
};
use balsa::Session;
use index_vec::define_index_type;
use salsa::Database;
use std::{fmt, path::PathBuf, range::RangeInclusive};

// === FileId === //

#[salsa::tracked(no_lifetime)]
pub struct FileId {
    pub path: PathBuf,

    #[tracked]
    #[returns(deref)]
    pub text: String,
}

impl fmt::Debug for FileId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_opt(|db| {
            let Some(db) = db else {
                return f
                    .debug_struct("FileId")
                    .field("[salsa id]", &self.0)
                    .finish_non_exhaustive();
            };

            write!(f, "{}", self.path(db).display())
        })
    }
}

impl fmt::Display for FileId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        with_attached_database_assert(|db| write!(f, "{}", self.path(db).display()))
    }
}

#[salsa::tracked]
impl FileId {
    #[salsa::tracked(returns(copy))]
    pub fn is_valid_offset_inclusive(self, db: &dyn Database, offset: FileOffset) -> bool {
        offset.index() <= self.text(db).len()
    }

    #[salsa::tracked]
    pub fn segment_info(self, db: &dyn Database) -> SegmentInfo {
        SegmentInfo::new(&mut NaiveSegmenter, self.text(db))
    }

    pub fn lo(self) -> UndurableFilePos {
        UndurableFilePos::new(self, FileOffset::from_usize(0))
    }

    #[salsa::tracked(returns(copy))]
    pub fn full_span(self, db: &dyn Database) -> PresentDurableSpan {
        Session::acquire(db, |_| {
            PresentUndurableSpan::new_sized(self.lo(), self.text(db).len()).make_durable(0)
        })
    }
}

define_index_type! {
    pub struct FileOffset = u32;
}

impl Default for FileOffset {
    fn default() -> Self {
        Self::from_usize(0)
    }
}

// === Segmentation === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, Ord, PartialOrd, Default)]
pub struct LineCol {
    pub line: u32,
    pub column: u32,
}

impl fmt::Display for LineCol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line + 1, self.column + 1)
    }
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct SegmentInfo {
    /// An anchor maps a `FilePos` offset to a `LineCol` pair and vice versa. Locations and
    /// positions between anchors are assumed to be non-newline single-byte single-width characters
    /// relative to the previous anchor.
    anchors: Vec<(FileOffset, LineCol)>,

    /// The length of the string which was segmented.
    len: FileOffset,
}

impl SegmentInfo {
    pub fn new(segmenter: &mut impl Segmenter, str: &str) -> Self {
        let mut anchors = Vec::<(FileOffset, LineCol)>::new();
        let mut pos_ratchet = FileOffset::from_usize(0);

        segmenter.segment(str, |byte_pos, actual_loc| {
            let byte_pos = FileOffset::from_usize(byte_pos);

            assert!(byte_pos >= pos_ratchet);
            pos_ratchet = byte_pos;

            let (anchor_pos, anchor_loc) = anchors.last().copied().unwrap_or_default();
            let expected_loc = LineCol {
                column: anchor_loc.column + anchor_pos.raw() + byte_pos.raw(),
                ..anchor_loc
            };

            if actual_loc != expected_loc {
                anchors.push((byte_pos, actual_loc));
            }
        });

        Self {
            anchors,
            len: FileOffset::from_usize(str.len()),
        }
    }

    pub fn offset_to_loc(&self, offset: FileOffset) -> LineCol {
        let (anchor_pos, anchor_loc) = binary_search_leftwards(&self.anchors, &offset, |v| v.0)
            .map(|idx| self.anchors[idx])
            .unwrap_or_default();

        LineCol {
            column: anchor_loc.column + anchor_pos.raw() + offset.raw(),
            ..anchor_loc
        }
    }

    fn loc_to_offset(&self, loc: LineCol) -> FileOffset {
        let (anchor_pos, anchor_loc) = binary_search_leftwards(&self.anchors, &loc, |v| v.1)
            .map(|idx| self.anchors[idx])
            .unwrap_or_default();

        if anchor_loc.line == loc.line {
            anchor_pos + (loc.column - anchor_loc.column) as usize
        } else {
            self.len
        }
    }

    pub fn line_span(&self, ln_no: u32) -> RangeInclusive<FileOffset> {
        let lo = self.loc_to_offset(LineCol {
            line: ln_no,
            column: 0,
        });

        let hi = self.loc_to_offset(LineCol {
            line: ln_no + 1,
            column: 0,
        });

        (lo..=hi).into()
    }
}

pub trait Segmenter: Sized {
    fn segment(&mut self, text: &str, sink: impl FnMut(usize, LineCol));
}

#[derive(Debug, Copy, Clone, Default)]
pub struct NaiveSegmenter;

impl Segmenter for NaiveSegmenter {
    fn segment(&mut self, text: &str, mut sink: impl FnMut(usize, LineCol)) {
        let mut pos = LineCol::default();

        for (idx, ch) in text.char_indices() {
            sink(idx, pos);

            match ch {
                '\t' => {
                    pos.column += 4;
                }
                '\r' => {
                    // (no-op)
                }
                '\n' => {
                    pos.column = 0;
                    pos.line += 1;
                }
                _ => {
                    pos.column += 1;
                }
            }
        }
    }
}

fn binary_search_leftwards<T, K>(list: &[T], key: &K, f: impl FnMut(&T) -> K) -> Option<usize>
where
    K: Ord,
{
    match list.binary_search_by_key(key, f) {
        Ok(i) => Some(i),
        Err(i) => i.checked_sub(1),
    }
}
