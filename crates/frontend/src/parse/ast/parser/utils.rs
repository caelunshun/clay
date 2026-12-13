use crate::{
    base::{LeafDiag, Level, Span},
    parse::{
        ast::{
            AnyPunct, Keyword, PunctSeq, WeakKeyword,
            entry::{C, P},
        },
        token::{
            GroupDelimiter, Ident, Lifetime, Punct, TokenCharLit, TokenGroup, TokenMatcher,
            TokenNumLit, TokenPunct, TokenStrLit, token_matcher,
        },
        utils::Matcher as _,
    },
    punct, symbol,
};
use balsa::Session;

pub fn match_any_ident(c: C<'db>) -> Option<Ident<'db>> {
    c.lookahead(|c| Some(*c.eat()?.ident()?))
}

pub fn match_kw(kw: Keyword) -> impl TokenMatcher<Output = Option<Ident<'db>>> {
    token_matcher(kw.expectation_name(), move |c, _h| {
        match_any_ident(c).filter(|v| !v.raw && v.text == kw.symbol())
    })
}

pub fn match_weak_kw(kw: WeakKeyword) -> impl TokenMatcher<Output = Option<Ident<'db>>> {
    token_matcher(kw.expectation_name(), move |c, _h| {
        match_any_ident(c).filter(|v| !v.raw && v.text == kw.symbol())
    })
}

pub fn match_ident() -> impl TokenMatcher<Output = Option<Ident<'db>>> {
    token_matcher(symbol!(s, "identifier"), move |c, h| {
        let ident = match_any_ident(c)?;

        if ident.raw {
            return Some(ident);
        }

        if Keyword::try_new(ident.text.as_str(&Session::fetch())).is_some() {
            h.hint(LeafDiag::new(
                Level::Note,
                format_args!("`{}` is a reserved keyword", ident.text),
            ));

            return None;
        }

        Some(ident)
    })
}

pub fn match_group(group: GroupDelimiter) -> impl TokenMatcher<Output = Option<TokenGroup<'db>>> {
    token_matcher(group.opening_name(), move |c, _| {
        Some(c.eat()?.group().filter(|v| v.delimiter == group)?.clone())
    })
}

pub fn match_eos(p: P<'db>) -> bool {
    let closing_name = p.cursor_unsafe().iter.group().delimiter.closing_name();

    p.expect(closing_name, |v| v.eat().is_none())
}

pub fn match_punct_any(punct: AnyPunct) -> impl TokenMatcher<Output = Option<Span<'db>>> {
    token_matcher(punct.expectation_name(), move |c, _| match punct {
        AnyPunct::Single(punct) => match_punct(punct).consume(c).map(|v| v.span),
        AnyPunct::Seq(punct) => match_punct_seq(punct).consume(c),
    })
}

pub fn match_punct(punct: Punct) -> impl TokenMatcher<Output = Option<TokenPunct<'db>>> {
    token_matcher(punct.expectation_name(), move |c, _| {
        c.eat()
            .and_then(|v| v.punct())
            .filter(|v| v.ch == punct)
            .copied()
    })
}

pub fn match_punct_disambiguate(
    punct: Punct,
    with: &'static [PunctSeq],
) -> impl TokenMatcher<Output = Option<TokenPunct<'db>>> {
    token_matcher(punct.expectation_name(), move |c, _| {
        let orig = c.clone();
        let matched = match_punct(punct).consume(c)?;

        if with
            .iter()
            .any(|&seq| match_punct_seq(seq).peek(&orig).is_some())
        {
            return None;
        }

        Some(matched)
    })
}

pub fn match_punct_seq(punct: PunctSeq) -> impl TokenMatcher<Output = Option<Span<'db>>> {
    token_matcher(punct.expectation_name(), move |c, _| {
        let start = c.next_span();

        if punct.seq().iter().enumerate().all(|(idx, &v)| {
            match_punct(v)
                .consume(c)
                .is_some_and(|p| idx == 0 || p.glued)
        }) {
            Some(start.to(c.prev_span()))
        } else {
            None
        }
    })
}

pub fn match_str_lit() -> impl TokenMatcher<Output = Option<TokenStrLit<'db>>> {
    token_matcher(symbol!(s, "string literal"), |c, _| {
        c.eat().and_then(|v| v.str_lit()).copied()
    })
}

pub fn match_char_lit() -> impl TokenMatcher<Output = Option<TokenCharLit<'db>>> {
    token_matcher(symbol!(s, "character literal"), |c, _| {
        c.eat().and_then(|v| v.char_lit()).copied()
    })
}

pub fn match_num_lit() -> impl TokenMatcher<Output = Option<TokenNumLit<'db>>> {
    token_matcher(symbol!(s, "numeric literal"), |c, _| {
        c.eat().and_then(|v| v.num_lit()).copied()
    })
}

pub fn match_lifetime() -> impl TokenMatcher<Output = Option<Lifetime<'db>>> {
    token_matcher(symbol!(s, "lifetime"), |c, _| {
        c.eat().and_then(|v| v.lifetime()).copied()
    })
}

pub struct Delimited<E> {
    pub elems: Vec<E>,
    pub trailing: bool,
}

impl<E> Delimited<E> {
    pub fn is_multi(&self) -> bool {
        self.elems.len() != 1 || self.trailing
    }

    pub fn into_singleton(mut self) -> Result<E, Vec<E>> {
        if !self.is_multi() {
            Ok(self.elems.pop().unwrap())
        } else {
            Err(self.elems)
        }
    }
}

pub fn parse_delimited_until_terminator<C: ?Sized, E>(
    p: P<'db>,
    cx: &mut C,
    mut match_elem: impl FnMut(P<'db>, &mut C) -> E,
    mut match_delimiter: impl FnMut(P<'db>, &mut C) -> bool,
    mut match_terminator: impl FnMut(P<'db>, &mut C) -> bool,
) -> Delimited<E> {
    let mut elems = Vec::new();

    let trailing = loop {
        if match_terminator(p, cx) {
            break !elems.is_empty();
        }

        elems.push(match_elem(p, cx));

        if match_terminator(p, cx) {
            break false;
        }

        if !match_delimiter(p, cx) {
            if !match_terminator(p, cx) {
                p.stuck().ignore_about_to_break();
            }

            break false;
        }
    };

    Delimited { elems, trailing }
}

pub fn parse_comma_group<E>(p: P<'db>, mut match_elem: impl FnMut(P<'db>) -> E) -> Delimited<E> {
    parse_delimited_until_terminator(
        p,
        &mut (),
        |p, _| match_elem(p),
        |p, _| match_punct(punct!(',')).expect(p).is_some(),
        |p, _| match_eos(p),
    )
}
