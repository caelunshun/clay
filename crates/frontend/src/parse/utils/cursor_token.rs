use crate::{
    base::{HasSpan, Span, Symbol},
    parse::utils::{
        AtomSimplify, Cursor, Delimited, LookaheadResult, Matcher, Parser, ParserLike, StuckHinter,
    },
    syntax::ast::{TokenGroup, TokenTree},
};
use std::slice;

pub type TokenParser<'g> = Parser<RawTokenCursor<'g>>;
pub type TokenCursor<'ch> = Cursor<RawTokenCursor<'ch>>;

#[derive(Debug, Clone)]
pub struct RawTokenCursor<'a> {
    group: &'a TokenGroup,
    tokens: slice::Iter<'a, TokenTree>,
}

impl<'a> RawTokenCursor<'a> {
    pub fn new(group: &'a TokenGroup) -> Self {
        Self {
            group,
            tokens: group.tokens.iter(),
        }
    }

    pub fn group(&self) -> &'a TokenGroup {
        self.group
    }
}

impl<'a> From<&'a TokenGroup> for RawTokenCursor<'a> {
    fn from(value: &'a TokenGroup) -> Self {
        Self::new(value)
    }
}

impl<'a> Iterator for RawTokenCursor<'a> {
    type Item = TokenCursorElement<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        Some(match self.tokens.next() {
            Some(token) => TokenCursorElement::Token(token),
            None => TokenCursorElement::Ending(self.end_span()),
        })
    }
}

impl Delimited for RawTokenCursor<'_> {
    fn start_span(&self) -> Span {
        self.group.span.relative_to_lo(0, 1)
    }

    fn end_span(&self) -> Span {
        self.group.span.relative_to_hi(0, 1)
    }
}

#[derive(Debug, Copy, Clone)]
pub enum TokenCursorElement<'a> {
    Ending(Span),
    Token(&'a TokenTree),
}

impl HasSpan for TokenCursorElement<'_> {
    fn span(&self) -> Span {
        match *self {
            TokenCursorElement::Ending(span) => span,
            TokenCursorElement::Token(token) => token.span(),
        }
    }
}

impl<'a> AtomSimplify for TokenCursorElement<'a> {
    type Simplified = Option<&'a TokenTree>;

    fn simplify(self) -> Self::Simplified {
        match self {
            TokenCursorElement::Ending(_) => None,
            TokenCursorElement::Token(token) => Some(token),
        }
    }

    fn is_eos(&self) -> bool {
        match self {
            TokenCursorElement::Ending(..) => true,
            TokenCursorElement::Token(..) => false,
        }
    }
}

pub trait TokenMatcher: for<'a> Matcher<RawTokenCursor<'a>> {}

impl<T> TokenMatcher for T where T: for<'a> Matcher<RawTokenCursor<'a>> {}

pub trait TokenParserLike<'a>: ParserLike<Cursor = RawTokenCursor<'a>> {}

impl<'a, T> TokenParserLike<'a> for T where T: ParserLike<Cursor = RawTokenCursor<'a>> {}

pub fn token_matcher<F, R>(name: Symbol, matcher: F) -> (Symbol, F)
where
    F: Fn(&mut Cursor<RawTokenCursor<'_>>, &mut StuckHinter<'_>) -> R,
    R: LookaheadResult,
{
    (name, matcher)
}
