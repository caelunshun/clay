use crate::{
    base::{HasSpan, Span, Symbol},
    parse::utils::{
        AtomSimplify, Cursor, Delimited, LookaheadResult, Matcher, Parser, StuckHinter,
    },
};

pub type CharParser<'ch> = Parser<RawCharCursor<'ch>>;
pub type CharCursor<'ch> = Cursor<RawCharCursor<'ch>>;

#[derive(Debug, Clone)]
pub struct RawCharCursor<'a> {
    span: Span,
    iter: std::str::CharIndices<'a>,
}

impl<'a> RawCharCursor<'a> {
    pub fn new(span: Span, contents: &'a str) -> Self {
        Self {
            span,
            iter: contents.char_indices(),
        }
    }

    pub fn remaining_text(&self) -> &'a str {
        self.iter.as_str()
    }
}

impl Delimited for RawCharCursor<'_> {
    fn start_span(&self) -> Span {
        self.span.shrink_to_lo()
    }

    fn end_span(&self) -> Span {
        self.span.shrink_to_hi()
    }
}

impl Iterator for RawCharCursor<'_> {
    type Item = SpannedChar;

    fn next(&mut self) -> Option<Self::Item> {
        let Some((pos, ch)) = self.iter.next() else {
            return Some(SpannedChar {
                ch: None,
                span: self.end_span(),
            });
        };

        Some(SpannedChar {
            ch: Some(ch),
            span: self.span.relative_to_lo(pos, ch.len_utf8()),
        })
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SpannedChar {
    pub ch: Option<char>,
    pub span: Span,
}

impl AtomSimplify for SpannedChar {
    type Simplified = Option<char>;

    fn simplify(self) -> Self::Simplified {
        self.ch
    }

    fn is_eos(&self) -> bool {
        self.ch.is_none()
    }
}

impl HasSpan for SpannedChar {
    fn span(&self) -> Span {
        self.span
    }
}

pub trait SpanCharMatcher: for<'a> Matcher<RawCharCursor<'a>> {}

impl<T> SpanCharMatcher for T where T: for<'a> Matcher<RawCharCursor<'a>> {}

pub fn span_char_matcher<F, R>(name: Symbol, matcher: F) -> (Symbol, F)
where
    F: Fn(&mut Cursor<RawCharCursor>, &mut StuckHinter<'_>) -> R,
    R: LookaheadResult,
{
    (name, matcher)
}
