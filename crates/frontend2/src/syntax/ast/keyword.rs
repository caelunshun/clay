use crate::{
    base::{Symbol, symbol},
    syntax::ast::{Punct, punct},
    utils::lang::{ConstFmt, const_str_eq},
};
use salsa::Database;
use std::{fmt, iter, slice};

// === Keywords === //

macro_rules! define_keywords {
    ($(
        struct $ty_name:ident {
            $( $name:ident = $text:literal ),* $(,)?
        }
    )*) => {$(
        #[derive(Copy, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
        pub enum $ty_name {
            $($name,)*
        }

        impl $ty_name {
            pub const fn new(v: &str) -> Self {
                $(if const_str_eq(v, $text) {
                    return Self::$name;
                })*

                let mut f = ConstFmt::new();

                f.write('`');
                f.write_str(v);
                f.write_str("` is not a valid `Punct`");

                panic!("{}", f.finish());
            }

            pub fn try_new(v: &str) -> Option<Self> {
                match v {
                    $($text => Some(Self::$name),)*
                    _ => None,
                }
            }

            pub const fn str(self) -> &'static str {
                match self {
                    $(Self::$name => $text,)*
                }
            }

            pub fn symbol<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
                match self {
                    $(Self::$name => symbol!(db, $text),)*
                }
            }

            pub fn expectation_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
                match self {
                    $(Self::$name => symbol!(db, concat!("`", $text, "`")),)*
                }
            }
        }
    )*};
}

impl fmt::Debug for Keyword {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.str().fmt(f)
    }
}

define_keywords! {
    struct Keyword {
        As = "as",
        Break = "break",
        Const = "const",
        Continue = "continue",
        Crate = "crate",
        Dyn = "dyn",
        Else = "else",
        Enum = "enum",
        False = "false",
        Fn = "fn",
        For = "for",
        Hole = "_",
        If = "if",
        Impl = "impl",
        In = "in",
        Let = "let",
        Loop = "loop",
        Match = "match",
        Mod = "mod",
        Move = "move",
        Mut = "mut",
        Priv = "priv",
        Pub = "pub",
        Ref = "ref",
        Return = "return",
        SelfLower = "self",
        SelfUpper = "Self",
        Static = "static",
        Struct = "struct",
        Super = "super",
        Trait = "trait",
        True = "true",
        Type = "type",
        Union = "union",
        Use = "use",
        While = "while",
    }

    struct WeakKeyword {
        Longer = "longer",
        Shorter = "shorter",
    }
}

#[macro_export]
macro_rules! kw {
    ($kw:expr) => {
        const { $crate::syntax::ast::Keyword::new($kw) }
    };
}

pub use kw;

#[macro_export]
macro_rules! weak_kw {
    ($kw:expr) => {
        const { $crate::syntax::ast::WeakKeyword::new($kw) }
    };
}

pub use weak_kw;

// === Punctuation sequences === //

macro_rules! define_punct_seqs {
    ($($name:ident = $($text:literal)*),* $(,)?) => {
        #[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
        pub enum PunctSeq {
            $($name,)*
        }

        impl PunctSeq {
            #[allow(non_snake_case)]
            pub const VARIANTS: [Self; 0 $(+ { let $name = (); _ = $name; 1 })*]
                = [$(Self::$name,)*];

            pub const fn new(v: &str) -> Self {
                $(if const_str_eq(v, concat!($($text),*)) {
                    return Self::$name;
                })*

                let mut f = ConstFmt::new();

                f.write('`');
                f.write_str(v);
                f.write_str("` is not a valid `Punct`");

                panic!("{}", f.finish());
            }

            pub fn try_new(v: &str) -> Option<Self> {
                match v {
                    $(concat!($($text),*) => Some(Self::$name),)*
                    _ => None,
                }
            }

            pub const fn seq(self) -> &'static [Punct] {
                match self {
                    $(Self::$name => &[$( punct!($text), )*],)*
                }
            }

            pub fn bare_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
                match self {
                    $(Self::$name => symbol!(db, concat!(
                        $($text,)*
                    )),)*
                }
            }

            pub fn expectation_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
                match self {
                    $(Self::$name => symbol!(db, concat!(
                        "`",
                        $($text,)*
                        "`"
                    )),)*
                }
            }

            pub fn variants() -> iter::Copied<slice::Iter<'static, PunctSeq>> {
                Self::VARIANTS.iter().copied()
            }
        }
    };
}

define_punct_seqs! {
    Arrow = '-' '>',
    AssignAdd = '+' '=',
    AssignBitAnd = '&' '=',
    AssignBitOr = '|' '=',
    AssignBitXor = '^' '=',
    AssignDiv = '/' '=',
    AssignMul = '*' '=',
    AssignRem = '%' '=',
    AssignSub = '-' '=',
    BiDots = '.' '.',
    DotDotEq = '.' '.' '=',
    Geq = '>' '=',
    Leq = '<' '=',
    LogicalAnd = '&' '&',
    LogicalEq = '=' '=',
    LogicalNeq = '!' '=',
    LogicalOr = '|' '|',
    Pow = '^' '^',
    Shl = '<' '<',
    ShlAssign = '<' '<' '=',
    Shr = '>' '>',
    ShrAssign = '>' '>' '=',
    TriDots = '.' '.' '.',
    Turbo = ':' ':',
    WideArrow = '=' '>',
}

#[macro_export]
macro_rules! puncts {
    ($kw:expr) => {
        const { $crate::syntax::ast::PunctSeq::new($kw) }
    };
}

pub use puncts;

// === AnyPunct === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AnyPunct {
    Single(Punct),
    Seq(PunctSeq),
}

impl AnyPunct {
    pub fn bare_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        match self {
            AnyPunct::Single(v) => v.bare_name(db),
            AnyPunct::Seq(v) => v.bare_name(db),
        }
    }

    pub fn expectation_name<'db>(self, db: &'db dyn Database) -> Symbol<'db> {
        match self {
            AnyPunct::Single(v) => v.expectation_name(db),
            AnyPunct::Seq(v) => v.expectation_name(db),
        }
    }
}

impl From<Punct> for AnyPunct {
    fn from(value: Punct) -> Self {
        Self::Single(value)
    }
}

impl From<PunctSeq> for AnyPunct {
    fn from(value: PunctSeq) -> Self {
        Self::Seq(value)
    }
}
