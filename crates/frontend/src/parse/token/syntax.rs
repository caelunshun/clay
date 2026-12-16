use crate::{
    base::{HasSpan, Span, Symbol},
    parse::{
        ast::Keyword,
        utils::{
            AtomSimplify, Cursor, Delimited, LookaheadResult, Matcher, Parser, ParserLike,
            StuckHinter,
        },
    },
    semantic::syntax::{FloatKind, IntKind},
    symbol,
    utils::lang::ConstFmt,
};
use balsa::Session;
use smallvec::SmallVec;
use std::{
    fmt::{self, Display, Write},
    ops::Deref,
    rc::Rc,
    slice, str,
};

// === TokenStream === //

#[derive(Debug, Clone, Hash, Eq, PartialEq, Default)]
pub struct TokenStream(Rc<Vec<TokenTree>>);

impl TokenStream {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn tokens_mut(&mut self) -> &mut Vec<TokenTree> {
        Rc::make_mut(&mut self.0)
    }

    pub fn push(&mut self, token: impl Into<TokenTree>) {
        self.tokens_mut().push(token.into());
    }
}

impl Deref for TokenStream {
    type Target = [TokenTree];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<'a> IntoIterator for &'a TokenStream {
    type Item = &'a TokenTree;
    type IntoIter = slice::Iter<'a, TokenTree>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

// === TokenTree === //

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub enum TokenTree {
    Group(TokenGroup),
    Ident(Ident),
    Lifetime(Lifetime),
    Punct(TokenPunct),
    NumLit(TokenNumLit),
    StrLit(TokenStrLit),
    CharLit(TokenCharLit),
}

impl AtomSimplify for TokenTree {
    type Simplified = Self;

    fn simplify(self) -> Self::Simplified {
        self
    }

    fn is_eos(&self) -> bool {
        false
    }
}

impl HasSpan for TokenTree {
    fn span(&self, s: &Session) -> Span {
        match self {
            Self::Group(v) => v.span(s),
            Self::Ident(v) => v.span(s),
            Self::Lifetime(v) => v.span(s),
            Self::Punct(v) => v.span(s),
            Self::NumLit(v) => v.span(s),
            Self::StrLit(v) => v.span(s),
            Self::CharLit(v) => v.span(s),
        }
    }
}

macro_rules! token_tree_converters {
    ($($variant:ident: $ty:ty),*$(,)?) => {
        $(
            impl From<$ty> for TokenTree {
                fn from(value: $ty) -> Self {
                    Self::$variant(value)
                }
            }
        )*

        paste::paste! {
            impl TokenTree {
                $(
                    pub fn [<$variant:snake>](&self) -> Option<&$ty> {
                        match self {
                            Self::$variant(v) => Some(v),
                            _ => None,
                        }
                    }

                    pub fn [<$variant:snake _mut>](&mut self) -> Option<&mut $ty> {
                        match self {
                            Self::$variant(v) => Some(v),
                            _ => None,
                        }
                    }

                    pub fn [<into_$variant:snake>](self) -> Result<$ty, Self> {
                        match self {
                            Self::$variant(v) => Ok(v),
                            v => Err(v),
                        }
                    }
                )*
            }
        }
    };
}

token_tree_converters! {
    Group: TokenGroup,
    Ident: Ident,
    Lifetime: Lifetime,
    Punct: TokenPunct,
    NumLit: TokenNumLit,
    StrLit: TokenStrLit,
    CharLit: TokenCharLit,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq)]
pub struct TokenGroup {
    pub span: Span,
    pub delimiter: GroupDelimiter,
    pub tokens: TokenStream,
}

impl HasSpan for TokenGroup {
    fn span(&self, _s: &Session) -> Span {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum GroupDelimiter {
    Brace,
    Bracket,
    Paren,
    File,
    Macro,
}

impl GroupDelimiter {
    pub const OPENABLE: [Self; 3] = [Self::Brace, Self::Bracket, Self::Paren];
    pub const CLOSEABLE: [Self; 4] = [Self::Brace, Self::Bracket, Self::Paren, Self::File];

    pub fn opening(self) -> char {
        match self {
            GroupDelimiter::Brace => '{',
            GroupDelimiter::Bracket => '[',
            GroupDelimiter::Paren => '(',
            GroupDelimiter::File | GroupDelimiter::Macro => unreachable!(),
        }
    }

    pub fn opening_name(self, s: &Session) -> Symbol {
        match self {
            GroupDelimiter::Brace => symbol!(s, "`{`"),
            GroupDelimiter::Bracket => symbol!(s, "`[`"),
            GroupDelimiter::Paren => symbol!(s, "`(`"),
            GroupDelimiter::File | GroupDelimiter::Macro => unreachable!(),
        }
    }

    pub fn closing(self) -> Option<char> {
        match self {
            GroupDelimiter::Brace => Some('}'),
            GroupDelimiter::Bracket => Some(']'),
            GroupDelimiter::Paren => Some(')'),
            GroupDelimiter::File => None,
            GroupDelimiter::Macro => unreachable!(),
        }
    }

    pub fn closing_name(self, s: &Session) -> Symbol {
        match self {
            GroupDelimiter::Brace => symbol!(s, "`}`"),
            GroupDelimiter::Bracket => symbol!(s, "`]`"),
            GroupDelimiter::Paren => symbol!(s, "`)`"),
            GroupDelimiter::File => symbol!(s, "end-of-file"),
            GroupDelimiter::Macro => unreachable!(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct Ident {
    pub span: Span,
    pub text: Symbol,
    pub raw: bool,
}

impl Ident {
    pub fn new(span: Span, text: Symbol) -> Self {
        Self {
            span: span,
            text,
            raw: true,
        }
    }

    pub fn with_span(self, span: Span) -> Self {
        Self {
            span: span,
            text: self.text,
            raw: self.raw,
        }
    }

    pub fn matches_unescaped(self, kw: Symbol) -> bool {
        !self.raw && self.text == kw
    }

    pub fn matches_kw(self, s: &Session, kw: Keyword) -> bool {
        self.matches_unescaped(kw.symbol(s))
    }
}

impl HasSpan for Ident {
    fn span(&self, _s: &Session) -> Span {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct Lifetime {
    pub span: Span,
    pub name: Symbol,
}

impl HasSpan for Lifetime {
    fn span(&self, _s: &Session) -> Span {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct TokenPunct {
    pub span: Span,
    pub ch: Punct,
    pub glued: bool,
}

impl HasSpan for TokenPunct {
    fn span(&self, _s: &Session) -> Span {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct TokenStrLit {
    pub span: Span,
    pub kind: StrLitKind,
    pub value: Symbol,
}

impl HasSpan for TokenStrLit {
    fn span(&self, _s: &Session) -> Span {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum StrLitKind {
    Utf8Slice,
    ByteLiteral,
    NulTerminated,
}

impl StrLitKind {
    pub const VARIANTS: [Self; 3] = [Self::Utf8Slice, Self::ByteLiteral, Self::NulTerminated];

    pub fn prefix(self, s: &Session) -> Symbol {
        match self {
            Self::Utf8Slice => symbol!(s, ""),
            Self::ByteLiteral => symbol!(s, "b"),
            Self::NulTerminated => symbol!(s, "c"),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct TokenNumLit {
    pub span: Span,
    pub kind: TokenNumLitKind,
}

impl HasSpan for TokenNumLit {
    fn span(&self, _s: &Session) -> Span {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum TokenNumLitKind {
    Integral {
        base: NumLitBase,
        value: Symbol,
        suffix: Option<IntegralKind>,
    },
    Floating {
        int_part: Symbol,
        dec_part: Option<Symbol>,
        exp_part: Option<Symbol>,
        suffix: Option<FloatKind>,
    },
}

impl TokenNumLitKind {
    pub fn split_by_dot(self, s: &Session) -> SmallVec<[TokenNumLitKind; 2]> {
        match self {
            TokenNumLitKind::Integral { .. } | TokenNumLitKind::Floating { dec_part: None, .. } => {
                SmallVec::from_iter([self])
            }
            TokenNumLitKind::Floating {
                int_part,
                dec_part: Some(dec_part),
                exp_part,
                suffix,
            } => SmallVec::from_iter([
                TokenNumLitKind::Floating {
                    int_part,
                    dec_part: None,
                    exp_part: None,
                    suffix: None,
                },
                TokenNumLitKind::Floating {
                    int_part: symbol!(s, ""),
                    dec_part: Some(dec_part),
                    exp_part,
                    suffix,
                },
            ]),
        }
    }

    pub fn lit(self, s: &Session) -> impl fmt::Display {
        fmt::from_fn(move |f| match self {
            TokenNumLitKind::Integral {
                base,
                value,
                suffix,
            } => {
                base.lit_prefix().fmt(f)?;
                f.write_str(value.text(s))?;

                if let Some(suffix) = suffix {
                    suffix.lit_suffix().fmt(f)?;
                }

                Ok(())
            }
            TokenNumLitKind::Floating {
                int_part,
                dec_part,
                exp_part,
                suffix,
            } => {
                f.write_str(int_part.text(s))?;

                if let Some(dec_part) = dec_part {
                    f.write_char('.')?;
                    f.write_str(dec_part.text(s))?;
                }

                if let Some(exp_part) = exp_part {
                    f.write_char('e')?;
                    f.write_str(exp_part.text(s))?;
                }

                if let Some(suffix) = suffix {
                    suffix.lit_suffix().fmt(f)?;
                }

                Ok(())
            }
        })
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum IntegralKind {
    Int(IntKind),
    Uint(IntKind),
    Float(FloatKind),
}

impl IntegralKind {
    pub fn lit_suffix(self) -> impl fmt::Display {
        fmt::from_fn(move |f| match self {
            IntegralKind::Int(kind) => {
                write!(f, "i{}", kind.bits())
            }
            IntegralKind::Uint(kind) => {
                write!(f, "u{}", kind.bits())
            }
            IntegralKind::Float(kind) => fmt::Display::fmt(&kind.lit_suffix(), f),
        })
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum NumLitBase {
    Decimal,
    Binary,
    Hexadecimal,
    Octal,
}

impl NumLitBase {
    pub fn lit_prefix(self) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            f.write_str(match self {
                NumLitBase::Decimal => "",
                NumLitBase::Binary => "0b",
                NumLitBase::Hexadecimal => "0x",
                NumLitBase::Octal => "0o",
            })
        })
    }

    pub fn name(self, s: &Session) -> Symbol {
        match self {
            NumLitBase::Decimal => symbol!(s, "decimal"),
            NumLitBase::Binary => symbol!(s, "binary"),
            NumLitBase::Hexadecimal => symbol!(s, "hexadecimal"),
            NumLitBase::Octal => symbol!(s, "octal"),
        }
    }

    pub fn digit_name(self, s: &Session) -> Symbol {
        match self {
            NumLitBase::Decimal => symbol!(s, "decimal digit"),
            NumLitBase::Binary => symbol!(s, "binary digit"),
            NumLitBase::Hexadecimal => symbol!(s, "hexadecimal digit"),
            NumLitBase::Octal => symbol!(s, "octal digit"),
        }
    }

    pub fn radix(self) -> u32 {
        match self {
            NumLitBase::Decimal => 10,
            NumLitBase::Binary => 2,
            NumLitBase::Hexadecimal => 16,
            NumLitBase::Octal => 8,
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct TokenCharLit {
    pub span: Span,
    pub value: char,
}

impl HasSpan for TokenCharLit {
    fn span(&self, _s: &Session) -> Span {
        self.span
    }
}

// === Punct === //

macro_rules! define_puncts {
    (
        $($name:ident = $ch:literal),*
        $(,)*
    ) => {
        #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
        pub enum Punct {
            $($name),*
        }

        impl Punct {
            pub const CHARSET: &str = concat!($($ch),*);

            pub const fn try_new(ch: char) -> Option<Self> {
                match ch {
                    $($ch => Some(Self::$name),)*
                    _ => None
                }
            }

            pub const fn char(self) -> char {
                match self {
                    $(Self::$name => $ch,)*
                }
            }

            pub fn bare_name(self, s: &Session) -> Symbol {
                match self {
                    $(Self::$name => symbol!(s, concat!($ch)),)*
                }
            }

            pub fn expectation_name(self, s: &Session) -> Symbol {
                match self {
                    $(Self::$name => symbol!(s, concat!("`", $ch, "`")),)*
                }
            }
        }
    };
}

impl Punct {
    pub const fn new(ch: char) -> Self {
        let Some(ch) = Self::try_new(ch) else {
            let mut f = ConstFmt::new();

            f.write('`');
            f.write(ch);
            f.write_str("` is not a valid `Punct`");

            panic!("{}", f.finish());
        };

        ch
    }
}

define_puncts! {
    Equals = '=',
    Lt = '<',
    Gt = '>',
    Exclaim = '!',
    Tilde = '~',
    Plus = '+',
    Minus = '-',
    Asterisk = '*',
    Slash = '/',
    Percent = '%',
    Caret = '^',
    Ampersand = '&',
    Pipe = '|',
    Arobase = '@',
    Period = '.',
    Comma = ',',
    Semicolon = ';',
    Colon = ':',
    Octothorpe = '#',
    Dollar = '$',
    Question = '?',
    SingleQuote = '\'',
}

#[macro_export]
macro_rules! punct {
    ($ch:expr) => {
        const { $crate::parse::token::Punct::new($ch) }
    };
}

pub use punct;

// === TokenCursor === //

pub type TokenParser<'g> = Parser<RawTokenCursor<'g>>;
pub type TokenCursor<'ch> = Cursor<RawTokenCursor<'ch>>;

#[derive(Debug, Clone)]
pub struct RawTokenCursor<'a> {
    group: &'a TokenGroup,
    tokens: std::slice::Iter<'a, TokenTree>,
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
        Span::new_sized(self.group.span.lo, 1)
    }

    fn end_span(&self) -> Span {
        Span::new_sized(self.group.span.hi - 1u32, 1)
    }
}

#[derive(Debug, Copy, Clone)]
pub enum TokenCursorElement<'a> {
    Ending(Span),
    Token(&'a TokenTree),
}

impl HasSpan for TokenCursorElement<'_> {
    fn span(&self, s: &Session) -> Span {
        match *self {
            TokenCursorElement::Ending(span) => span,
            TokenCursorElement::Token(token) => token.span(s),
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
