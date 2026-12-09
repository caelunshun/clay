use crate::{
    base::{HasSpan, Span, SpanHashable, Symbol},
    symbol,
    syntax::{
        ast::Keyword,
        types::{FloatKind, IntKind},
    },
    utils::lang::ConstFmt,
};
use salsa::{Database, SalsaValue};
use smallvec::SmallVec;
use std::{
    fmt::{self, Display, Write},
    ops::Deref,
    rc::Rc,
    slice, str,
};

// === TokenStream === //

#[derive(Debug, Clone, Default, SalsaValue)]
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

impl<'a, 'db> IntoIterator for &'a TokenStream<'db> {
    type Item = &'a TokenTree<'db>;
    type IntoIter = slice::Iter<'a, TokenTree<'db>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

// === TokenTree === //

#[derive(Debug, Clone, SalsaValue)]
pub enum TokenTree<'db> {
    Group(TokenGroup<'db>),
    Ident(Ident<'db>),
    Lifetime(Lifetime<'db>),
    Punct(TokenPunct<'db>),
    NumLit(TokenNumLit<'db>),
    StrLit(TokenStrLit<'db>),
    CharLit(TokenCharLit<'db>),
}

impl<'db> HasSpan<'db> for TokenTree<'db> {
    fn span(&self, db: &'db dyn Database) -> Span<'db> {
        match self {
            Self::Group(v) => v.span(db),
            Self::Ident(v) => v.span(db),
            Self::Lifetime(v) => v.span(db),
            Self::Punct(v) => v.span(db),
            Self::NumLit(v) => v.span(db),
            Self::StrLit(v) => v.span(db),
            Self::CharLit(v) => v.span(db),
        }
    }
}

macro_rules! token_tree_converters {
    ($($variant:ident: $ty:ident),*$(,)?) => {
        $(
            impl<'db> From<$ty<'db>> for TokenTree<'db> {
                fn from(value: $ty<'db>) -> Self {
                    Self::$variant(value)
                }
            }
        )*

        paste::paste! {
            impl<'db> TokenTree<'db> {
                $(
                    pub fn [<$variant:snake>](&self) -> Option<&$ty<'db>> {
                        match self {
                            Self::$variant(v) => Some(v),
                            _ => None,
                        }
                    }

                    pub fn [<$variant:snake _mut>](&mut self) -> Option<&mut $ty<'db>> {
                        match self {
                            Self::$variant(v) => Some(v),
                            _ => None,
                        }
                    }

                    pub fn [<into_$variant:snake>](self) -> Result<$ty<'db>, Self> {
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

#[derive(Debug, Clone, SalsaValue)]
pub struct TokenGroup<'db> {
    pub span: Span<'db>,
    pub delimiter: GroupDelimiter,
    pub tokens: TokenStream<'db>,
}

impl<'db> HasSpan<'db> for TokenGroup<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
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

    pub fn opening_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        match self {
            GroupDelimiter::Brace => symbol!(db, "`{`"),
            GroupDelimiter::Bracket => symbol!(db, "`[`"),
            GroupDelimiter::Paren => symbol!(db, "`(`"),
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

    pub fn closing_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        match self {
            GroupDelimiter::Brace => symbol!(db, "`}`"),
            GroupDelimiter::Bracket => symbol!(db, "`]`"),
            GroupDelimiter::Paren => symbol!(db, "`)`"),
            GroupDelimiter::File => symbol!(db, "end-of-file"),
            GroupDelimiter::Macro => unreachable!(),
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct Ident<'db> {
    pub span: SpanHashable<'db>,
    pub text: Symbol<'db>,
    pub raw: bool,
}

impl<'db> Ident<'db> {
    pub fn new(span: Span<'db>, text: Symbol<'db>) -> Self {
        Self {
            span: span.to_hashable(),
            text,
            raw: true,
        }
    }

    pub fn with_span(self, span: Span<'db>) -> Self {
        Self {
            span: span.to_hashable(),
            text: self.text,
            raw: self.raw,
        }
    }

    pub fn matches_unescaped(self, kw: Symbol) -> bool {
        !self.raw && self.text == kw
    }

    pub fn matches_kw(self, db: &dyn Database, kw: Keyword) -> bool {
        self.matches_unescaped(kw.symbol(db))
    }
}

impl<'db> HasSpan<'db> for Ident<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
        self.span.inner()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct Lifetime<'db> {
    pub span: SpanHashable<'db>,
    pub name: Symbol<'db>,
}

impl<'db> HasSpan<'db> for Lifetime<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
        self.span.inner()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct TokenPunct<'db> {
    pub span: SpanHashable<'db>,
    pub ch: Punct,
    pub glued: bool,
}

impl<'db> HasSpan<'db> for TokenPunct<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
        self.span.inner()
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct TokenStrLit<'db> {
    pub span: Span<'db>,
    pub kind: StrLitKind,
    pub value: Symbol<'db>,
}

impl<'db> HasSpan<'db> for TokenStrLit<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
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

    pub fn prefix<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        match self {
            Self::Utf8Slice => symbol!(db, ""),
            Self::ByteLiteral => symbol!(db, "b"),
            Self::NulTerminated => symbol!(db, "c"),
        }
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct TokenNumLit<'db> {
    pub span: Span<'db>,
    pub kind: TokenNumLitKind<'db>,
}

impl<'db> HasSpan<'db> for TokenNumLit<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
        self.span
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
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
    pub fn split_by_dot(self, db: &'db dyn Database) -> SmallVec<[TokenNumLitKind<'db>; 2]> {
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
                    int_part: symbol!(db, ""),
                    dec_part: Some(dec_part),
                    exp_part,
                    suffix,
                },
            ]),
        }
    }

    pub fn lit(self, db: &'db dyn Database) -> impl fmt::Display {
        fmt::from_fn(move |f| match self {
            TokenNumLitKind::Integral {
                base,
                value,
                suffix,
            } => {
                base.lit_prefix().fmt(f)?;
                f.write_str(value.text(db))?;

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
                f.write_str(int_part.text(db))?;

                if let Some(dec_part) = dec_part {
                    f.write_char('.')?;
                    f.write_str(dec_part.text(db))?;
                }

                if let Some(exp_part) = exp_part {
                    f.write_char('e')?;
                    f.write_str(exp_part.text(db))?;
                }

                if let Some(suffix) = suffix {
                    suffix.lit_suffix().fmt(f)?;
                }

                Ok(())
            }
        })
    }
}

#[derive(Debug, Copy, Clone)]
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

    pub fn name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        match self {
            NumLitBase::Decimal => symbol!(db, "decimal"),
            NumLitBase::Binary => symbol!(db, "binary"),
            NumLitBase::Hexadecimal => symbol!(db, "hexadecimal"),
            NumLitBase::Octal => symbol!(db, "octal"),
        }
    }

    pub fn digit_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        match self {
            NumLitBase::Decimal => symbol!(db, "decimal digit"),
            NumLitBase::Binary => symbol!(db, "binary digit"),
            NumLitBase::Hexadecimal => symbol!(db, "hexadecimal digit"),
            NumLitBase::Octal => symbol!(db, "octal digit"),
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

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct TokenCharLit<'db> {
    pub span: Span<'db>,
    pub value: char,
}

impl<'db> HasSpan<'db> for TokenCharLit<'db> {
    fn span(&self, _db: &'db dyn Database) -> Span<'db> {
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

            pub fn bare_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
                match self {
                    $(Self::$name => symbol!(db, concat!($ch)),)*
                }
            }

            pub fn expectation_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
                match self {
                    $(Self::$name => symbol!(db, concat!("`", $ch, "`")),)*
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
        const { $crate::syntax::ast::Punct::new($ch) }
    };
}

pub use punct;
