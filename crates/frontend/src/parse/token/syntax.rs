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
use salsa::SalsaValue;
use smallvec::SmallVec;
use std::{
    fmt::{self, Display, Write},
    ops::Deref,
    rc::Rc,
    slice, str,
};

// === TokenStream === //

#[derive(Debug, Clone, Hash, Eq, PartialEq, Default, SalsaValue)]
pub struct TokenStream<'db>(Rc<Vec<TokenTree<'db>>>);

impl<'db> TokenStream<'db> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn tokens_mut(&mut self) -> &mut Vec<TokenTree<'db>> {
        Rc::make_mut(&mut self.0)
    }

    pub fn push(&mut self, token: impl Into<TokenTree<'db>>) {
        self.tokens_mut().push(token.into());
    }
}

impl<'db> Deref for TokenStream<'db> {
    type Target = [TokenTree<'db>];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<'db, 'a> IntoIterator for &'a TokenStream<'db> {
    type Item = &'a TokenTree<'db>;
    type IntoIter = slice::Iter<'a, TokenTree<'db>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

// === TokenTree === //

#[derive(Debug, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum TokenTree<'db> {
    Group(TokenGroup<'db>),
    Ident(Ident<'db>),
    Lifetime(Lifetime<'db>),
    Punct(TokenPunct<'db>),
    NumLit(TokenNumLit<'db>),
    StrLit(TokenStrLit<'db>),
    CharLit(TokenCharLit<'db>),
}

impl<'db> AtomSimplify for TokenTree<'db> {
    type Simplified = Self;

    fn simplify(self) -> Self::Simplified {
        self
    }

    fn is_eos(&self) -> bool {
        false
    }
}

impl<'db> HasSpan<'db> for TokenTree<'db> {
    fn span(&self, s: &'db Session) -> Span<'db> {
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
            impl<'db> From<$ty> for TokenTree<'db> {
                fn from(value: $ty) -> Self {
                    Self::$variant(value)
                }
            }
        )*

        paste::paste! {
            impl<'db> TokenTree<'db> {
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
    Group: TokenGroup<'db>,
    Ident: Ident<'db>,
    Lifetime: Lifetime<'db>,
    Punct: TokenPunct<'db>,
    NumLit: TokenNumLit<'db>,
    StrLit: TokenStrLit<'db>,
    CharLit: TokenCharLit<'db>,
}

#[derive(Debug, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TokenGroup<'db> {
    pub span: Span<'db>,
    pub delimiter: GroupDelimiter,
    pub tokens: TokenStream<'db>,
}

impl<'db> HasSpan<'db> for TokenGroup<'db> {
    fn span(&self, _s: &'db Session) -> Span<'db> {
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

    pub fn opening_name<'db>(self, s: &'db Session) -> Symbol<'db> {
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

    pub fn closing_name<'db>(self, s: &'db Session) -> Symbol<'db> {
        match self {
            GroupDelimiter::Brace => symbol!(s, "`}`"),
            GroupDelimiter::Bracket => symbol!(s, "`]`"),
            GroupDelimiter::Paren => symbol!(s, "`)`"),
            GroupDelimiter::File => symbol!(s, "end-of-file"),
            GroupDelimiter::Macro => unreachable!(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct Ident<'db> {
    pub span: Span<'db>,
    pub text: Symbol<'db>,
    pub raw: bool,
}

impl<'db> Ident<'db> {
    pub fn new(span: Span<'db>, text: Symbol<'db>) -> Self {
        Self {
            span: span,
            text,
            raw: true,
        }
    }

    pub fn with_span(self, span: Span<'db>) -> Self {
        Self {
            span: span,
            text: self.text,
            raw: self.raw,
        }
    }

    pub fn matches_unescaped(self, kw: Symbol<'db>) -> bool {
        !self.raw && self.text == kw
    }

    pub fn matches_kw(self, s: &'db Session, kw: Keyword) -> bool {
        self.matches_unescaped(kw.symbol(s))
    }
}

impl<'db> HasSpan<'db> for Ident<'db> {
    fn span(&self, _s: &'db Session) -> Span<'db> {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct Lifetime<'db> {
    pub span: Span<'db>,
    pub name: Symbol<'db>,
}

impl<'db> HasSpan<'db> for Lifetime<'db> {
    fn span(&self, _s: &'db Session) -> Span<'db> {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TokenPunct<'db> {
    pub span: Span<'db>,
    pub ch: Punct,
    pub glued: bool,
}

impl<'db> HasSpan<'db> for TokenPunct<'db> {
    fn span(&self, s: &'db Session) -> Span<'db> {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TokenStrLit<'db> {
    pub span: Span<'db>,
    pub kind: StrLitKind,
    pub value: Symbol<'db>,
}

impl<'db> HasSpan<'db> for TokenStrLit<'db> {
    fn span(&self, _s: &'db Session) -> Span<'db> {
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

    pub fn prefix<'db>(self, s: &'db Session) -> Symbol<'db> {
        match self {
            Self::Utf8Slice => symbol!(s, ""),
            Self::ByteLiteral => symbol!(s, "b"),
            Self::NulTerminated => symbol!(s, "c"),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TokenNumLit<'db> {
    pub span: Span<'db>,
    pub kind: TokenNumLitKind<'db>,
}

impl<'db> HasSpan<'db> for TokenNumLit<'db> {
    fn span(&self, _s: &'db Session) -> Span<'db> {
        self.span
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum TokenNumLitKind<'db> {
    Integral {
        base: NumLitBase,
        value: Symbol<'db>,
        suffix: Option<IntegralKind>,
    },
    Floating {
        int_part: Symbol<'db>,
        dec_part: Option<Symbol<'db>>,
        exp_part: Option<Symbol<'db>>,
        suffix: Option<FloatKind>,
    },
}

impl<'db> TokenNumLitKind<'db> {
    pub fn split_by_dot(self, s: &'db Session) -> SmallVec<[TokenNumLitKind<'db>; 2]> {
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

    pub fn lit(self, s: &'db Session) -> impl fmt::Display {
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

    pub fn name<'db>(self, s: &'db Session) -> Symbol<'db> {
        match self {
            NumLitBase::Decimal => symbol!(s, "decimal"),
            NumLitBase::Binary => symbol!(s, "binary"),
            NumLitBase::Hexadecimal => symbol!(s, "hexadecimal"),
            NumLitBase::Octal => symbol!(s, "octal"),
        }
    }

    pub fn digit_name<'db>(self, s: &'db Session) -> Symbol<'db> {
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

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TokenCharLit<'db> {
    pub span: Span<'db>,
    pub value: char,
}

impl<'db> HasSpan<'db> for TokenCharLit<'db> {
    fn span(&self, _s: &'db Session) -> Span<'db> {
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

            pub fn bare_name<'db>(self, s: &'db Session) -> Symbol<'db> {
                match self {
                    $(Self::$name => symbol!(s, concat!($ch)),)*
                }
            }

            pub fn expectation_name<'db>(self, s: &'db Session) -> Symbol<'db> {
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

pub type TokenParser<'db, 'g> = Parser<'db, RawTokenCursor<'db, 'g>>;
pub type TokenCursor<'db, 'ch> = Cursor<'db, RawTokenCursor<'db, 'ch>>;

#[derive(Debug, Clone)]
pub struct RawTokenCursor<'db, 'a> {
    group: &'a TokenGroup<'db>,
    tokens: std::slice::Iter<'a, TokenTree<'db>>,
}

impl<'db, 'a> RawTokenCursor<'db, 'a> {
    pub fn new(group: &'a TokenGroup<'db>) -> Self {
        Self {
            group,
            tokens: group.tokens.iter(),
        }
    }

    pub fn group(&self) -> &'a TokenGroup<'db> {
        self.group
    }
}

impl<'db, 'a> From<&'a TokenGroup<'db>> for RawTokenCursor<'db, 'a> {
    fn from(value: &'a TokenGroup<'db>) -> Self {
        Self::new(value)
    }
}

impl<'db, 'a> Iterator for RawTokenCursor<'db, 'a> {
    type Item = TokenCursorElement<'db, 'a>;

    fn next(&mut self) -> Option<Self::Item> {
        Some(match self.tokens.next() {
            Some(token) => TokenCursorElement::Token(token),
            None => TokenCursorElement::Ending(self.end_span()),
        })
    }
}

impl<'db> Delimited for RawTokenCursor<'db, '_> {
    fn start_span(&self) -> Span<'db> {
        Span::new_sized(self.group.span.lo, 1)
    }

    fn end_span(&self) -> Span<'db> {
        Span::new_sized(self.group.span.hi - 1u32, 1)
    }
}

#[derive(Debug, Copy, Clone)]
pub enum TokenCursorElement<'db, 'a> {
    Ending(Span<'db>),
    Token(&'a TokenTree<'db>),
}

impl<'db> HasSpan<'db> for TokenCursorElement<'db, '_> {
    fn span(&self, s: &'db Session) -> Span<'db> {
        match *self {
            TokenCursorElement::Ending(span) => span,
            TokenCursorElement::Token(token) => token.span(s),
        }
    }
}

impl<'db, 'a> AtomSimplify for TokenCursorElement<'db, 'a> {
    type Simplified = Option<&'a TokenTree<'db>>;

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

pub trait TokenMatcher: for<'a> Matcher<RawTokenCursor<'db, 'a>> {}

impl<T> TokenMatcher for T where T: for<'a> Matcher<RawTokenCursor<'db, 'a>> {}

pub trait TokenParserLike<'a>: ParserLike<Cursor = RawTokenCursor<'db, 'a>> {}

impl<'a, T> TokenParserLike<'a> for T where T: ParserLike<Cursor = RawTokenCursor<'db, 'a>> {}

pub fn token_matcher<F, R>(name: Symbol<'db>, matcher: F) -> (Symbol<'db>, F)
where
    F: Fn(&mut Cursor<'db, RawTokenCursor<'db, '_>>, &mut StuckHinter<'db, '_>) -> R,
    R: LookaheadResult,
{
    (name, matcher)
}
