use crate::{
    base::{Diag, ErrorGuaranteed, HardDiag, HasSpan, LeafDiag, Span, Symbol},
    flags::should_print_parse_expect_success,
    utils::format::{ListFormatter, SimpleListFormatGlue, format_list_into},
};
use clay_core::{FastHashSet, FastIndexMap};
use std::{
    fmt::{self, Debug},
    ops::{Deref, DerefMut},
    panic::Location,
};

// === Parser Core === //

#[derive(Debug, SalsaValue)]
pub struct Parser<'db, I> {
    /// The raw cursor to the stream we're parsing.
    cursor: Cursor<'db, I>,

    /// The set of items we could expect at a given position.
    expected: Vec<Expectation<'db>>,

    /// The set of hint diagnostics to emit if we get stuck on the current parse element.
    stuck_hints: Vec<LeafDiag<'db>>,

    /// What we would parse if we met an expectation specified in a block with this set. The `u64`
    /// represents the position of the cursor at which this expectation was set.
    to_parse: Option<(Symbol<'db>, u64)>,

    /// Whether we've encountered an error that still needs to recovered from by realigning the
    /// parser with a sensible portion of the input stream.
    needs_recovery: bool,

    /// The position at which the last stuck diagnostic was emitted. Ensures that we don't emit
    /// multiple stuck diagnostics for the same position, which could happen if we're trying to
    /// recover at an EOS. `u64::MAX` indicates the absence of a stuck diagnostic.
    last_stuck_diagnostic: u64,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
struct Expectation<'db> {
    what: Symbol<'db>,
    to_parse: Option<Symbol<'db>>,
}

impl<'db, I: CursorIter> Parser<'db, I> {
    pub fn new(raw: impl Into<I>) -> Self {
        Self {
            cursor: Cursor::new(raw.into()),
            to_parse: None,
            expected: Vec::new(),
            stuck_hints: Vec::new(),
            needs_recovery: false,
            last_stuck_diagnostic: u64::MAX,
        }
    }

    pub fn enter(&self, sub: impl Into<I>) -> Self {
        Self::new(sub.into())
    }

    fn moved_forwards(&mut self) {
        self.expected.clear();
        self.stuck_hints.clear();
    }

    #[must_use]
    #[track_caller]
    pub fn expect_covert_hinted<R>(
        &mut self,
        visible: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, I>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        let read_span = self.next_span();

        if self.needs_recovery {
            return R::default_reject();
        }

        let mut hinter = StuckHinter(Some(&mut self.stuck_hints));
        let res = self.cursor.lookahead(|c| f(c, &mut hinter));

        if res.is_ok() {
            if should_print_parse_expect_success() {
                eprintln!("Found {what} at {read_span} ({})", Location::caller());
            }

            self.moved_forwards();
        } else if visible {
            self.expected.push(Expectation {
                what,
                to_parse: self
                    .to_parse
                    .filter(|&(_, position)| self.cursor.position == position)
                    .map(|(what, _)| what),
            });
        }

        res
    }

    #[must_use]
    #[track_caller]
    pub fn expect_covert<R>(
        &mut self,
        visible: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, I>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert_hinted(visible, what, |c, _hinter| f(c))
    }

    #[must_use]
    #[track_caller]
    pub fn expect_hinted<R>(
        &mut self,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, I>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert_hinted(true, what, f)
    }

    #[must_use]
    #[track_caller]
    pub fn expect<R>(&mut self, what: Symbol<'db>, f: impl FnOnce(&mut Cursor<'db, I>) -> R) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert_hinted(true, what, |c, _hinter| f(c))
    }

    pub fn next_span(&self) -> Span<'db> {
        self.cursor.next_span()
    }

    pub fn next_span_not_eos(&self) -> Option<Span<'db>> {
        self.cursor.next_span_not_eos()
    }

    pub fn prev_span(&self) -> Span<'db> {
        self.cursor.prev_span()
    }

    pub fn prev_span_not_sof(&self) -> Option<Span<'db>> {
        self.cursor.prev_span_not_sof()
    }

    pub fn to_parse_guard(&mut self, what: Symbol<'db>) -> ParserGuard<'db, '_, I> {
        ParserGuard {
            old_to_parse: self.to_parse.replace((what, self.cursor.position)),
            parser: self,
        }
    }

    pub fn to_parse<R>(&mut self, what: Symbol<'db>, f: impl FnOnce(&mut Self) -> R) -> R {
        f(&mut self.to_parse_guard(what))
    }

    pub fn hint_syntactic(
        &mut self,
        f: impl FnOnce(&mut Cursor<'db, I>, &mut StuckHinter<'db, '_>),
    ) {
        f(
            &mut self.cursor.clone(),
            &mut StuckHinter(Some(&mut self.stuck_hints)),
        )
    }

    pub fn hint_if_passes<R>(
        &mut self,
        parse: impl FnOnce(&mut Cursor<'db, I>, &mut StuckHinter<'db, '_>) -> R,
        gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) where
        R: LookaheadResult,
    {
        self.hint_syntactic(|c, hinter| {
            let start = c.next_span();
            let res = parse(c, hinter);
            if res.is_ok() {
                hinter.hint(gen_diag(start.to(c.prev_span()), res));
            }
        });
    }

    #[track_caller]
    pub fn expect_or_hint<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        parse: impl FnOnce(&mut Cursor<'db, I>, &mut StuckHinter<'db, '_>) -> R,
        gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        if is_expected {
            self.expect_hinted(what, parse)
        } else {
            self.hint_if_passes(parse, gen_diag);
            R::default_reject()
        }
    }

    #[track_caller]
    pub fn maybe_expect<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, I>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        if is_expected {
            self.expect_hinted(what, f)
        } else {
            R::default_reject()
        }
    }

    pub fn hint(&mut self, diag: LeafDiag<'db>) {
        self.stuck_hints.push(diag);
    }

    #[track_caller]
    pub fn stuck(&mut self) -> StuckResult {
        if self.needs_recovery {
            self.moved_forwards();

            return StuckResult::NeverRecovered(ErrorGuaranteed::new_unchecked());
        }

        self.needs_recovery = true;

        // Ensure that we only emit a single diagnostic for this position.
        if self.last_stuck_diagnostic == self.cursor.position {
            self.moved_forwards();

            return StuckResult::NeverRecovered(ErrorGuaranteed::new_unchecked());
        }

        self.last_stuck_diagnostic = self.cursor.position;

        // Emit a diagnostic.
        let mut msg = String::new();

        msg.push_str("expected ");

        if self.expected.is_empty() {
            msg.push_str("nothing (this is likely a bug)");
        }

        // Filter out duplicate expectations, preferring earlier (and thus higher priority) attempts
        // to match something over later ones.
        {
            let mut expected_names = FastHashSet::default();
            self.expected.retain(|v| expected_names.insert(v.what));
        }

        let mut categorized_expectations = FastIndexMap::<Symbol, Vec<Symbol>>::default();
        let mut basic_expectations = Vec::new();

        for &Expectation { what, to_parse } in self.expected.iter() {
            match to_parse {
                Some(category) => {
                    categorized_expectations
                        .entry(category)
                        .or_default()
                        .push(what);
                }
                None => {
                    basic_expectations.push(what);
                }
            }
        }

        let mut list_fmt = ListFormatter::default();

        for (to_parse, whats) in categorized_expectations {
            list_fmt
                .push(
                    &mut msg,
                    fmt::from_fn(|f| {
                        write!(f, "{to_parse}")?;
                        f.write_str(" (")?;
                        format_list_into(f, &whats, SimpleListFormatGlue::OR_LIST)?;
                        f.write_str(")")?;

                        Ok(())
                    }),
                    SimpleListFormatGlue::OR_LIST,
                )
                .unwrap();
        }

        list_fmt
            .push_many(&mut msg, basic_expectations, SimpleListFormatGlue::OR_LIST)
            .unwrap();

        list_fmt
            .finish(&mut msg, SimpleListFormatGlue::OR_LIST)
            .unwrap();

        let (main_span, unexpected_secondary) = 'fmt: {
            let Some(prev_span) = self.prev_span_not_sof() else {
                break 'fmt (self.next_span(), None);
            };

            let Some(next_span) = self.next_span_not_eos() else {
                break 'fmt (prev_span.shrink_to_hi(), None);
            };

            let (Some(prev_loc), Some(next_loc)) = (prev_span.hi.loc(), next_span.lo.loc()) else {
                break 'fmt (prev_span.shrink_to_hi(), None);
            };

            if next_loc.line == prev_loc.line {
                break 'fmt (next_span, None);
            }

            (prev_span.shrink_to_hi(), Some(next_span))
        };

        let mut diag = Diag::span_err(main_span, msg);

        if let Some(unexpected_secondary) = unexpected_secondary {
            diag.push_secondary(unexpected_secondary, "unexpected syntax");
        }

        diag.children.extend_from_slice(&self.stuck_hints);

        self.moved_forwards();

        StuckResult::RefutedAll(diag.emit())
    }

    pub fn stuck_custom(&mut self, diag: HardDiag<'db>) -> StuckResult {
        self.moved_forwards();

        if self.needs_recovery {
            return StuckResult::NeverRecovered(ErrorGuaranteed::new_unchecked());
        }

        self.needs_recovery = true;

        if self.last_stuck_diagnostic == self.cursor.position {
            return StuckResult::NeverRecovered(ErrorGuaranteed::new_unchecked());
        }

        StuckResult::RefutedAll(diag.emit())
    }

    pub fn needs_recovery(&self) -> bool {
        self.needs_recovery
    }

    pub fn recover(&mut self, f: impl FnOnce(&mut Cursor<'db, I>) -> RecoveryOutcome) {
        if !self.needs_recovery {
            return;
        }

        let mut fork = self.cursor.clone();

        match f(&mut fork) {
            RecoveryOutcome::FullyRecovered => {
                self.needs_recovery = false;
                self.cursor = fork;
            }
            RecoveryOutcome::PartiallyRecovered => {
                self.cursor = fork;
            }
            RecoveryOutcome::RecoveryAborted => {
                _ = fork;
            }
        }
    }

    pub fn recover_until<R: LookaheadResult + DefaultReject>(
        &mut self,
        f: impl FnMut(&mut Cursor<'db, I>) -> R,
    ) {
        self.recover(|c| {
            c.eat();
            RecoveryOutcome::full_or_abort(c.eat_until(f).is_ok())
        });
    }

    pub fn recover_chomp(&mut self) {
        self.recover(|c| {
            c.eat();
            RecoveryOutcome::FullyRecovered
        });
    }

    pub fn stuck_immediate_recover(
        &mut self,
        f: impl FnOnce(&mut Cursor<'db, I>) -> RecoveryOutcome,
    ) -> StuckResult {
        let err = self.stuck();
        self.recover(f);
        err
    }

    pub fn cursor_unsafe(&self) -> &Cursor<'db, I> {
        &self.cursor
    }

    pub fn cursor_unsafe_mut(&mut self) -> &mut Cursor<'db, I> {
        &mut self.cursor
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
#[must_use]
pub enum StuckResult {
    RefutedAll(ErrorGuaranteed),
    NeverRecovered(ErrorGuaranteed),
}

impl StuckResult {
    pub fn error(self) -> ErrorGuaranteed {
        let (Self::RefutedAll(err) | Self::NeverRecovered(err)) = self;
        err
    }

    pub fn should_break(self) -> bool {
        match self {
            Self::RefutedAll(..) => false,
            Self::NeverRecovered(..) => true,
        }
    }

    pub fn ignore_not_in_loop(self) {}

    pub fn ignore_about_to_break(self) {}
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum RecoveryOutcome {
    FullyRecovered,
    PartiallyRecovered,
    RecoveryAborted,
}

impl RecoveryOutcome {
    pub fn full_or_abort(v: bool) -> Self {
        if v {
            Self::FullyRecovered
        } else {
            Self::RecoveryAborted
        }
    }
}

#[derive(Debug)]
pub struct ParserGuard<'db, 'a, I> {
    parser: &'a mut Parser<'db, I>,
    old_to_parse: Option<(Symbol<'db>, u64)>,
}

impl<'db, I> Deref for ParserGuard<'db, '_, I> {
    type Target = Parser<'db, I>;

    fn deref(&self) -> &Self::Target {
        self.parser
    }
}

impl<'db, I> DerefMut for ParserGuard<'db, '_, I> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.parser
    }
}

impl<'db, I> Drop for ParserGuard<'db, '_, I> {
    fn drop(&mut self) {
        self.parser.to_parse = self.old_to_parse;
    }
}

#[derive(Debug)]
pub struct StuckHinter<'db, 'a>(pub Option<&'a mut Vec<LeafDiag<'db>>>);

impl<'db> StuckHinter<'db, '_> {
    pub const fn new_dummy() -> Self {
        Self(None)
    }

    pub fn hint(&mut self, diag: LeafDiag<'db>) -> &mut Self {
        if let Some(inner) = &mut self.0 {
            inner.push(diag);
        }

        self
    }
}

// === Parser Helpers === //

pub trait ParserLike: Sized {
    type Cursor: CursorIter;
    type ParserGuard<'a>: DerefMut<Target = Self>
    where
        Self: 'a;

    fn emits_errors(&self) -> bool;

    fn enter(&self, sub: impl Into<Self::Cursor>) -> Self;

    #[must_use]
    #[track_caller]
    fn expect_covert_hinted<R>(
        &mut self,
        visible: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject;

    #[must_use]
    #[track_caller]
    fn expect_covert<R>(
        &mut self,
        visible: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject;

    #[must_use]
    #[track_caller]
    fn expect_hinted<R>(
        &mut self,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject;

    #[must_use]
    #[track_caller]
    fn expect<R>(
        &mut self,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject;

    fn next_span(&self) -> Span<'db>;

    fn next_span_not_eos(&self) -> Option<Span<'db>>;

    fn prev_span(&self) -> Span<'db>;

    fn prev_span_not_sof(&self) -> Option<Span<'db>>;

    fn to_parse_guard(&mut self, what: Symbol<'db>) -> Self::ParserGuard<'_>;

    fn to_parse<R>(&mut self, what: Symbol<'db>, f: impl FnOnce(&mut Self) -> R) -> R;

    fn hint_syntactic(
        &mut self,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>),
    );

    fn hint_if_passes<R>(
        &mut self,
        parse: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
        gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) where
        R: LookaheadResult;

    #[track_caller]
    fn expect_or_hint<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        parse: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
        gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) -> R
    where
        R: LookaheadResult + DefaultReject;

    #[track_caller]
    fn maybe_expect<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject;

    fn hint(&mut self, diag: LeafDiag<'db>);

    fn cursor_unsafe(&self) -> &Cursor<'db, Self::Cursor>;

    fn cursor_unsafe_mut(&mut self) -> &mut Cursor<'db, Self::Cursor>;
}

impl<'db, I: CursorIter> ParserLike for Parser<'db, I> {
    type Cursor = I;
    type ParserGuard<'a>
        = ParserGuard<'db, 'a, I>
    where
        Self: 'a;

    fn emits_errors(&self) -> bool {
        true
    }

    fn enter(&self, sub: impl Into<Self::Cursor>) -> Self {
        self.enter(sub)
    }

    fn expect_covert_hinted<R>(
        &mut self,
        visible: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert_hinted(visible, what, f)
    }

    fn expect_covert<R>(
        &mut self,
        visible: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert(visible, what, f)
    }

    fn expect_hinted<R>(
        &mut self,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_hinted(what, f)
    }

    fn expect<R>(
        &mut self,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect(what, f)
    }

    fn next_span(&self) -> Span<'db> {
        self.next_span()
    }

    fn next_span_not_eos(&self) -> Option<Span<'db>> {
        self.next_span_not_eos()
    }

    fn prev_span(&self) -> Span<'db> {
        self.prev_span()
    }

    fn prev_span_not_sof(&self) -> Option<Span<'db>> {
        self.prev_span_not_sof()
    }

    fn to_parse_guard(&mut self, what: Symbol<'db>) -> Self::ParserGuard<'_> {
        self.to_parse_guard(what)
    }

    fn to_parse<R>(&mut self, what: Symbol<'db>, f: impl FnOnce(&mut Self) -> R) -> R {
        self.to_parse(what, f)
    }

    fn hint_syntactic(
        &mut self,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>),
    ) {
        self.hint_syntactic(f);
    }

    fn hint_if_passes<R>(
        &mut self,
        parse: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
        gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) where
        R: LookaheadResult,
    {
        self.hint_if_passes(parse, gen_diag);
    }

    fn expect_or_hint<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        parse: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
        gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_or_hint(is_expected, what, parse, gen_diag)
    }

    fn maybe_expect<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.maybe_expect(is_expected, what, f)
    }

    fn hint(&mut self, diag: LeafDiag<'db>) {
        self.hint(diag);
    }

    fn cursor_unsafe(&self) -> &Cursor<'db, Self::Cursor> {
        self.cursor_unsafe()
    }

    fn cursor_unsafe_mut(&mut self) -> &mut Cursor<'db, Self::Cursor> {
        self.cursor_unsafe_mut()
    }
}

impl<'db, I: CursorIter> ParserLike for Cursor<'db, I> {
    type Cursor = I;

    type ParserGuard<'a>
        = &'a mut Cursor<'db, I>
    where
        Self: 'a;

    fn emits_errors(&self) -> bool {
        false
    }

    fn enter(&self, sub: impl Into<Self::Cursor>) -> Self {
        Cursor::new(sub.into())
    }

    fn expect_covert_hinted<R>(
        &mut self,
        _visible: bool,
        _what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.lookahead(|c| f(c, &mut StuckHinter::new_dummy()))
    }

    fn expect_covert<R>(
        &mut self,
        visible: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert_hinted(visible, what, |c, _h| f(c))
    }

    fn expect_hinted<R>(
        &mut self,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert_hinted(true, what, f)
    }

    fn expect<R>(
        &mut self,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        self.expect_covert_hinted(true, what, |c, _h| f(c))
    }

    fn next_span(&self) -> Span<'db> {
        self.next_span()
    }

    fn next_span_not_eos(&self) -> Option<Span<'db>> {
        self.next_span_not_eos()
    }

    fn prev_span(&self) -> Span<'db> {
        self.prev_span()
    }

    fn prev_span_not_sof(&self) -> Option<Span<'db>> {
        self.prev_span_not_sof()
    }

    fn to_parse_guard(&mut self, _what: Symbol<'db>) -> Self::ParserGuard<'_> {
        self
    }

    fn to_parse<R>(&mut self, _what: Symbol<'db>, f: impl FnOnce(&mut Self) -> R) -> R {
        f(self)
    }

    fn hint_syntactic(
        &mut self,
        _f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>),
    ) {
        // (no-op)
    }

    fn hint_if_passes<R>(
        &mut self,
        _parse: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
        _gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) where
        R: LookaheadResult,
    {
        // (no-op)
    }

    fn expect_or_hint<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        parse: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
        _gen_diag: impl FnOnce(Span<'db>, R) -> LeafDiag<'db>,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        if is_expected {
            self.expect_hinted(what, parse)
        } else {
            R::default_reject()
        }
    }

    fn maybe_expect<R>(
        &mut self,
        is_expected: bool,
        what: Symbol<'db>,
        f: impl FnOnce(&mut Cursor<'db, Self::Cursor>, &mut StuckHinter<'db, '_>) -> R,
    ) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        if is_expected {
            self.expect_hinted(what, f)
        } else {
            R::default_reject()
        }
    }

    fn hint(&mut self, _diag: LeafDiag<'db>) {
        // (no-op)
    }

    fn cursor_unsafe(&self) -> &Cursor<'db, Self::Cursor> {
        self
    }

    fn cursor_unsafe_mut(&mut self) -> &mut Cursor<'db, Self::Cursor> {
        self
    }
}

pub trait Matcher<I: CursorIter> {
    type Handler: Fn(&mut Cursor<'db, I>, &mut StuckHinter<'db, '_>) -> Self::Output;
    type Output: LookaheadResult;

    fn expectation(&self) -> Symbol<'db>;

    fn matcher(&self) -> &Self::Handler;

    fn consume(&self, c: &mut Cursor<'db, I>) -> Self::Output {
        c.lookahead(|c| self.matcher()(c, &mut StuckHinter::new_dummy()))
    }

    fn peek(&self, c: &Cursor<'db, I>) -> Self::Output {
        self.matcher()(&mut c.clone(), &mut StuckHinter::new_dummy())
    }

    fn did_consume(&self, c: &mut Cursor<'db, I>) -> bool {
        self.consume(c).is_ok()
    }

    #[track_caller]
    fn expect(&self, p: &mut impl ParserLike<Cursor = I>) -> Self::Output
    where
        Self::Output: DefaultReject,
    {
        p.expect_hinted(self.expectation(), self.matcher())
    }

    #[track_caller]
    fn expect_to_parse(
        &self,
        p: &mut impl ParserLike<Cursor = I>,
        to_parse: Symbol<'db>,
    ) -> Self::Output
    where
        Self::Output: DefaultReject,
    {
        let mut p = p.to_parse_guard(to_parse);
        self.expect(&mut *p)
    }

    #[track_caller]
    fn expect_covert(&self, visible: bool, p: &mut impl ParserLike<Cursor = I>) -> Self::Output
    where
        Self::Output: DefaultReject,
    {
        p.expect_covert_hinted(visible, self.expectation(), self.matcher())
    }

    fn hint_if_match(
        &self,
        p: &mut impl ParserLike<Cursor = I>,
        gen_diag: impl FnOnce(Span<'db>, Self::Output) -> LeafDiag<'db>,
    ) {
        p.hint_if_passes(self.matcher(), gen_diag);
    }

    #[track_caller]
    fn expect_or_hint(
        &mut self,
        p: &mut impl ParserLike<Cursor = I>,
        is_expected: bool,
        gen_diag: impl FnOnce(Span<'db>, Self::Output) -> LeafDiag<'db>,
    ) -> Self::Output
    where
        Self::Output: DefaultReject,
    {
        p.expect_or_hint(is_expected, self.expectation(), self.matcher(), gen_diag)
    }

    #[track_caller]
    fn maybe_expect(
        &mut self,
        p: &mut impl ParserLike<Cursor = I>,
        is_expected: bool,
    ) -> Self::Output
    where
        Self::Output: DefaultReject,
    {
        p.maybe_expect(is_expected, self.expectation(), self.matcher())
    }
}

impl<'db, C, F, O> Matcher<C> for (Symbol<'db>, F)
where
    F: Fn(&mut Cursor<'db, C>, &mut StuckHinter<'db, '_>) -> O,
    O: LookaheadResult,
    C: CursorIter,
{
    type Handler = F;
    type Output = O;

    fn expectation(&self) -> Symbol<'db> {
        self.0
    }

    fn matcher(&self) -> &Self::Handler {
        &self.1
    }
}

// === Cursor === //

#[derive(Debug, Clone, SalsaValue)]
pub struct Cursor<'db, I> {
    pub iter: I,
    pub prev_span: Span<'db>,
    pub position: u64,
}

impl<'db, I: CursorIter> Cursor<'db, I> {
    pub fn new(raw: I) -> Self {
        Self {
            prev_span: raw.start_span(),
            iter: raw,
            position: 0,
        }
    }

    pub fn eat_full(&mut self) -> I::Item {
        let next = self.iter.next().unwrap();
        if !next.is_eos() {
            self.position += 1;
            self.prev_span = next.span();
        }
        next
    }

    pub fn peek_full(&self) -> I::Item {
        self.iter.clone().next().unwrap()
    }

    pub fn eat(&mut self) -> I::Simplified {
        self.eat_full().simplify()
    }

    pub fn peek(&self) -> I::Simplified {
        self.peek_full().simplify()
    }

    pub fn next_span(&self) -> Span<'db> {
        self.peek_full().span()
    }

    pub fn next_span_not_eos(&self) -> Option<Span<'db>> {
        (!self.peek_full().is_eos()).then(|| self.next_span())
    }

    pub fn prev_span(&self) -> Span<'db> {
        self.prev_span
    }

    pub fn prev_span_not_sof(&self) -> Option<Span<'db>> {
        (self.position > 0).then_some(self.prev_span)
    }

    pub fn lookahead<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R
    where
        R: LookaheadResult,
    {
        let mut fork = self.clone();
        let res = f(&mut fork);
        if res.is_ok() {
            *self = fork;
        }

        res
    }

    pub fn eat_until<R>(&mut self, mut f: impl FnMut(&mut Self) -> R) -> R
    where
        R: LookaheadResult + DefaultReject,
    {
        loop {
            if self.peek_full().is_eos() {
                break R::default_reject();
            }

            let res = f(&mut self.clone());

            if res.is_ok() {
                break res;
            }

            self.eat();
        }
    }
}

// === Traits === //

pub trait LookaheadResult {
    fn is_ok(&self) -> bool;
}

impl LookaheadResult for bool {
    fn is_ok(&self) -> bool {
        *self
    }
}

impl<T> LookaheadResult for Option<T> {
    fn is_ok(&self) -> bool {
        self.is_some()
    }
}

impl<T, E> LookaheadResult for Result<T, E> {
    fn is_ok(&self) -> bool {
        self.is_ok()
    }
}

pub trait DefaultReject: LookaheadResult {
    fn default_reject() -> Self;
}

impl DefaultReject for bool {
    fn default_reject() -> Self {
        false
    }
}

impl<T> DefaultReject for Option<T> {
    fn default_reject() -> Self {
        None
    }
}

impl<T, E: Default> DefaultReject for Result<T, E> {
    fn default_reject() -> Self {
        Err(E::default())
    }
}

pub trait AtomSimplify {
    type Simplified;

    fn simplify(self) -> Self::Simplified;

    fn is_eos(&self) -> bool;
}

pub trait Delimited {
    fn start_span(&self) -> Span<'db>;

    fn end_span(&self) -> Span<'db>;
}

pub trait CursorIter:
    Sized + Iterator<Item: AtomSimplify<Simplified = Self::Simplified> + HasSpan> + Clone + Delimited
{
    type Simplified;
}

impl<I, A, S> CursorIter for I
where
    I: Clone + Iterator<Item = A> + Delimited,
    A: AtomSimplify<Simplified = S> + HasSpan,
{
    type Simplified = S;
}

// === Standard Cursors === //

pub type CharParser<'db, 'ch> = Parser<'db, RawCharCursor<'db, 'ch>>;
pub type CharCursor<'db, 'ch> = Cursor<'db, RawCharCursor<'db, 'ch>>;

#[derive(Debug, Clone)]
pub struct RawCharCursor<'db, 'a> {
    span: Span<'db>,
    iter: std::str::CharIndices<'a>,
}

impl<'db, 'a> RawCharCursor<'db, 'a> {
    pub fn new(span: Span<'db>, contents: &'a str) -> Self {
        Self {
            span,
            iter: contents.char_indices(),
        }
    }

    pub fn remaining_text(&self) -> &'a str {
        self.iter.as_str()
    }
}

impl<'db> Delimited for RawCharCursor<'db, '_> {
    fn start_span(&self) -> Span<'db> {
        self.span.shrink_to_lo()
    }

    fn end_span(&self) -> Span<'db> {
        self.span.shrink_to_hi()
    }
}

impl<'db> Iterator for RawCharCursor<'db, '_> {
    type Item = SpannedChar<'db>;

    fn next(&mut self) -> Option<Self::Item> {
        let Some((pos, ch)) = self.iter.next() else {
            return Some(SpannedChar {
                ch: None,
                span: self.end_span(),
            });
        };

        Some(SpannedChar {
            ch: Some(ch),
            span: Span::new_sized(self.span.lo + pos, ch.len_utf8()),
        })
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct SpannedChar<'db> {
    pub ch: Option<char>,
    pub span: Span<'db>,
}

impl<'db> AtomSimplify for SpannedChar<'db> {
    type Simplified = Option<char>;

    fn simplify(self) -> Self::Simplified {
        self.ch
    }

    fn is_eos(&self) -> bool {
        self.ch.is_none()
    }
}

impl<'db> HasSpan<'db> for SpannedChar<'db> {
    fn span(&self, s: &'db Session) -> Span<'db> {
        self.span
    }
}

pub trait SpanCharMatcher: for<'a> Matcher<RawCharCursor<'db, 'a>> {}

impl<T> SpanCharMatcher for T where T: for<'a> Matcher<RawCharCursor<'db, 'a>> {}

pub fn span_char_matcher<F, R>(name: Symbol<'db>, matcher: F) -> (Symbol<'db>, F)
where
    F: Fn(&mut Cursor<'db, RawCharCursor<'db>>, &mut StuckHinter<'db, '_>) -> R,
    R: LookaheadResult,
{
    (name, matcher)
}
