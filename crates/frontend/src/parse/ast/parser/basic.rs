use crate::{
    base::{Diag, Span, Symbol},
    kw,
    parse::{
        ast::{
            AstAttribute, AstBarePath, AstMutability, AstOptMutability, AstParamedPath,
            AstParamedPathSegment, AstPathPart, AstRefPrefix, AstRefPrefixKind, AstTreePath,
            AstTreePathKind, AstVisibility, AstVisibilityKind, Keyword,
            entry::P,
            types::parse_generic_param_list,
            utils::{
                match_eos, match_group, match_ident, match_kw, match_lifetime, match_punct,
                match_punct_seq, parse_delimited_until_terminator,
            },
        },
        token::{
            GroupDelimiter, Lifetime, TokenCursor, TokenGroup, TokenMatcher, TokenParserLike,
            TokenStream, token_matcher,
        },
        utils::Matcher as _,
    },
    punct, puncts, symbol,
};
use std::rc::Rc;

pub fn parse_attributes(p: P<'db>) -> Vec<AstAttribute<'db>> {
    let mut attrs = Vec::new();

    while let Some(attr) = parse_attribute(p) {
        attrs.push(attr);
    }

    attrs
}

pub fn parse_attribute(p: P<'db>) -> Option<AstAttribute<'db>> {
    let start = p.next_span();

    let mut p = p.to_parse_guard(symbol!(s, "attribute"));
    let p = &mut *p;

    match_punct(punct!('#')).expect(p)?;

    let is_inner = match_punct(punct!('!')).expect(p).is_some();

    let Some(bracket) = match_group(GroupDelimiter::Bracket).expect(p) else {
        p.stuck().ignore_not_in_loop();
        return None;
    };

    let mut p2 = p.enter(&bracket);
    let p2 = &mut p2;

    let Some(path) = parse_bare_path(p2) else {
        p2.stuck().ignore_not_in_loop();
        return None;
    };

    let params = if let Some(parens) = match_group(GroupDelimiter::Paren).expect(p2) {
        parens
    } else {
        if !match_eos(p2) {
            p2.stuck().ignore_not_in_loop();
        }

        TokenGroup {
            span: Span::DUMMY,
            delimiter: GroupDelimiter::Paren,
            tokens: TokenStream::new(),
        }
    };

    Some(AstAttribute {
        span: start.to(p.prev_span()),
        is_inner,
        path,
        params,
    })
}

pub fn parse_bare_path(p: P<'db>) -> Option<AstBarePath<'db>> {
    let start = p.next_span();

    let mut p = p.to_parse_guard(symbol!(s, "path"));
    let p = &mut *p;

    let mut parts = Vec::new();

    loop {
        let Some(part) = parse_path_part(p) else {
            if !parts.is_empty() {
                p.stuck().ignore_about_to_break();
            }

            break;
        };

        parts.push(part);

        if match_punct_seq(puncts!("::")).expect(p).is_none() {
            break;
        }
    }

    if parts.is_empty() {
        return None;
    }

    Some(AstBarePath {
        span: start.to(p.prev_span()),
        parts: Rc::from(parts),
    })
}

pub fn parse_path_part(p: P<'db>) -> Option<AstPathPart<'db>> {
    let mut p = p.to_parse_guard(symbol!(s, "path part"));
    let p = &mut *p;

    if let Some(ident) = match_ident().expect(p) {
        return Some(AstPathPart::wrap_raw(ident));
    }

    for kw in [kw!("super"), kw!("crate"), kw!("self")] {
        if let Some(ident) = match_kw(kw).expect(p) {
            return Some(AstPathPart::wrap_raw(ident));
        }
    }

    None
}

pub fn parse_tree_path(p: P<'db>) -> Option<AstTreePath<'db>> {
    let start = p.next_span();

    let mut p = p.to_parse_guard(symbol!(s, "path"));
    let p = &mut *p;

    let mut parts = Vec::new();

    let had_trailing_turbo = loop {
        let Some(part) = parse_path_part(p) else {
            break true;
        };

        parts.push(part);

        if match_punct_seq(puncts!("::")).expect(p).is_none() {
            break false;
        }
    };

    if (parts.is_empty() || had_trailing_turbo)
        && let Some(punct) = match_punct(punct!('*')).expect(p)
    {
        return Some(AstTreePath {
            span: start.to(p.prev_span()),
            base: Rc::from(parts),
            kind: AstTreePathKind::Wild(punct.span),
        });
    }

    if !parts.is_empty() && !had_trailing_turbo {
        let rename = match_kw(kw!("as"))
            .expect(p)
            .and_then(|_| match_ident().expect(p));

        return Some(AstTreePath {
            span: start.to(p.prev_span()),
            base: Rc::from(parts),
            kind: AstTreePathKind::Direct(rename),
        });
    }

    if (parts.is_empty() || had_trailing_turbo)
        && let Some(group) = match_group(GroupDelimiter::Brace).expect(p)
    {
        let mut p2 = p.enter(&group);

        let children = parse_delimited_until_terminator(
            &mut p2,
            &mut (),
            |p, ()| parse_tree_path(p),
            |p, ()| match_punct(punct!(',')).expect(p).is_some(),
            |p, ()| match_eos(p),
        );

        return Some(AstTreePath {
            span: start.to(p.prev_span()),
            base: Rc::from(parts),
            kind: AstTreePathKind::Tree(children.elems.into_iter().flatten().collect()),
        });
    }

    if parts.is_empty() {
        return None;
    }

    p.stuck().ignore_not_in_loop();

    Some(AstTreePath {
        span: start.to(p.prev_span()),
        base: Rc::from(parts),
        kind: AstTreePathKind::Direct(None),
    })
}

pub fn parse_paramed_path(p: P<'db>) -> Option<AstParamedPath<'db>> {
    let mut p = p.to_parse_guard(symbol!(s, "path"));
    let p = &mut p;

    parse_paramed_path_no_guard(p)
}

pub fn parse_paramed_path_no_guard(p: P<'db>) -> Option<AstParamedPath<'db>> {
    let start = p.next_span();

    let mut parts = Vec::new();

    loop {
        let Some(part) = parse_path_part(p) else {
            if !parts.is_empty() {
                p.stuck().ignore_about_to_break();
            }

            break;
        };

        if match_punct_seq(puncts!("::")).expect(p).is_none() {
            parts.push(AstParamedPathSegment { part, args: None });
            break;
        }

        let args = parse_generic_param_list(p).map(Box::new);
        let args_is_some = args.is_some();

        parts.push(AstParamedPathSegment { part, args });

        if args_is_some && match_punct_seq(puncts!("::")).expect(p).is_none() {
            break;
        }
    }

    if parts.is_empty() {
        return None;
    }

    Some(AstParamedPath {
        span: start.to(p.prev_span()),
        segments: Rc::from(parts),
    })
}

pub fn match_mutability() -> impl TokenMatcher<Output = Option<AstMutability<'db>>> {
    token_matcher(symbol!(s, "mutability"), |c, _| {
        if let Some(kw) = match_kw(kw!("mut")).consume(c) {
            return Some(AstMutability::Mut(kw.span));
        }

        if let Some(kw) = match_kw(kw!("ref")).consume(c) {
            return Some(AstMutability::Ref(kw.span));
        }

        None
    })
}

pub fn parse_mutability<'g>(p: &mut impl TokenParserLike<'g>) -> AstOptMutability<'db> {
    match_mutability().expect(p).into()
}

pub fn parse_ref_prefix_kind<'g>(p: &mut impl TokenParserLike<'g>) -> Option<AstRefPrefixKind> {
    if match_punct(punct!('&')).expect(p).is_some() {
        return Some(AstRefPrefixKind::Regular);
    }

    if match_punct(punct!('@')).expect(p).is_some() {
        return Some(AstRefPrefixKind::Gc);
    }

    None
}

pub fn parse_ref_prefix<'g>(p: &mut impl TokenParserLike<'g>) -> Option<AstRefPrefix<'db>> {
    let start = p.next_span();

    let kind = parse_ref_prefix_kind(p)?;

    let lifetime = match kind {
        AstRefPrefixKind::Regular => match_lifetime().expect(p),
        AstRefPrefixKind::Gc => {
            if let Some(lt) = match_lifetime().expect_covert(false, p)
                && p.emits_errors()
            {
                Diag::span_err(
                    lt.span,
                    "lifetimes are not permitted for garbage collected references",
                )
                .emit();
            }

            Some(Lifetime {
                span: start,
                name: symbol!(s, "gc"),
            })
        }
    };

    Some(AstRefPrefix { kind, lifetime })
}

pub fn parse_visibility(p: P<'db>) -> AstVisibility<'db> {
    let mut p = p.to_parse_guard(symbol!(s, "visibility"));
    let p = &mut *p;

    let start = p.next_span();

    if let Some(vis) = parse_visibility_shortcut(p, symbol!(s, "`pub(crate)`"), kw!("crate")) {
        return vis;
    }

    if let Some(vis) = parse_visibility_shortcut(p, symbol!(s, "`pub(super)`"), kw!("super")) {
        return vis;
    }

    if let Some(vis) = parse_visibility_in_path(p) {
        return vis;
    }

    if match_kw(kw!("pub")).expect(p).is_some() {
        return AstVisibility {
            span: start.to(p.prev_span()),
            kind: AstVisibilityKind::Pub,
        };
    }

    if match_kw(kw!("priv")).expect(p).is_some() {
        return AstVisibility {
            span: start.to(p.prev_span()),
            kind: AstVisibilityKind::Priv,
        };
    }

    AstVisibility {
        span: start.shrink_to_lo(),
        kind: AstVisibilityKind::Implicit,
    }
}

pub fn parse_visibility_in_path(p: P<'db>) -> Option<AstVisibility<'db>> {
    let start = p.next_span();

    let mut group_keep_alive = None;

    let path_cursor = p.expect(symbol!(s, "`pub(in <...>)`"), |c| {
        match_kw(kw!("pub")).consume(c)?;

        let group = match_group(GroupDelimiter::Paren).consume(c)?;

        let mut c = TokenCursor::new((&*group_keep_alive.insert(group)).into());

        match_kw(kw!("in")).consume(&mut c)?;

        Some(c)
    })?;

    let mut p_inner = p.enter(path_cursor.iter);

    let Some(path) = parse_bare_path(&mut p_inner) else {
        p_inner.stuck().ignore_not_in_loop();

        return Some(AstVisibility {
            span: start.to(p.prev_span()),
            kind: AstVisibilityKind::Pub,
        });
    };

    if !match_eos(&mut p_inner) {
        p_inner.stuck().ignore_not_in_loop();
    }

    Some(AstVisibility {
        span: start.to(p.prev_span()),
        kind: AstVisibilityKind::PubIn(path),
    })
}

pub fn parse_visibility_shortcut(
    p: P<'db>,
    name: Symbol<'db>,
    kw: Keyword,
) -> Option<AstVisibility<'db>> {
    let start = p.next_span();

    let ident = p.expect(name, |c| {
        match_kw(kw!("pub")).consume(c)?;

        let group = match_group(GroupDelimiter::Paren).consume(c)?;

        let mut c = TokenCursor::new((&group).into());

        let kw_ident = match_kw(kw).consume(&mut c)?;

        if c.eat().is_some() {
            return None;
        }

        Some(kw_ident)
    })?;

    Some(AstVisibility {
        span: start.to(p.prev_span()),
        kind: AstVisibilityKind::PubIn(AstBarePath {
            span: ident.span,
            parts: Rc::from_iter([AstPathPart::wrap_raw(ident)]),
        }),
    })
}
