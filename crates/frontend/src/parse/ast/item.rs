use crate::{
    kw,
    parse::{
        ast::{
            basic::{parse_attributes, parse_tree_path, parse_visibility},
            entry::P,
            func::parse_func_def,
            types::{parse_generic_param_list, parse_trait_clause_list, parse_ty},
            utils::{
                match_eos, match_group, match_ident, match_kw, match_punct, parse_comma_group,
            },
        },
        utils::{Matcher as _, TokenParser},
    },
    punct, symbol,
    syntax::ast::{
        AstAttribute, AstEnumVariant, AstItem, AstItemBase, AstItemContainer, AstItemEnum,
        AstItemFn, AstItemImpl, AstItemInline, AstItemModule, AstItemStruct, AstItemTrait,
        AstItemTypeAlias, AstItemTypeAliasBody, AstItemUse, AstStructAnonField, AstStructKind,
        AstStructNamedField, GroupDelimiter,
    },
};

pub fn parse_item_container(p: P) -> AstItemContainer {
    let mut inner_attrs = Vec::new();
    let mut items = Vec::new();

    loop {
        p.recover_until(|c| {
            [
                kw!("pub"),
                kw!("priv"),
                kw!("struct"),
                kw!("enum"),
                kw!("use"),
                kw!("mod"),
                kw!("fn"),
            ]
            .into_iter()
            .any(|k| match_kw(k).consume(c).is_some())
        });

        let outer_attrs = if items.is_empty() {
            let mut outer_attrs = Vec::new();

            for attr in parse_attributes(p) {
                if attr.is_inner && outer_attrs.is_empty() {
                    inner_attrs.push(attr);
                } else {
                    outer_attrs.push(attr);
                }
            }

            outer_attrs
        } else {
            parse_attributes(p)
        };

        if let Some(item) = parse_item(p, outer_attrs) {
            items.push(AstItem::Inline(Box::new(item)));
            continue;
        }

        if match_eos(p) {
            break;
        }

        if p.stuck().should_break() {
            break;
        }
    }

    AstItemContainer { inner_attrs, items }
}

pub fn parse_item(p: P, outer_attrs: Vec<AstAttribute>) -> Option<AstItemInline> {
    let start = p.next_span();

    let vis = parse_visibility(p);

    let uncommitted = outer_attrs.is_empty() && vis.kind.is_omitted();

    let make_base = |p: &mut TokenParser| AstItemBase {
        span: start.to(p.prev_span()),
        outer_attrs,
        vis,
    };

    let mut p = p.to_parse_guard(symbol!("item"));
    let p = &mut *p;

    if match_kw(kw!("mod")).expect(p).is_some() {
        let Some(name) = match_ident().expect_to_parse(p, symbol!("module name")) else {
            return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
        };

        if let Some(group) = match_group(GroupDelimiter::Brace).expect(p) {
            return Some(AstItemInline::Mod(AstItemModule {
                name,
                contents: Some(parse_item_container(&mut p.enter(&group))),
                base: make_base(p),
            }));
        } else {
            if match_punct(punct!(';')).expect(p).is_none() {
                p.stuck().ignore_not_in_loop();
            }

            return Some(AstItemInline::Mod(AstItemModule {
                name,
                contents: None,
                base: make_base(p),
            }));
        }
    }

    if match_kw(kw!("type")).expect(p).is_some() {
        let Some(name) = match_ident().expect_to_parse(p, symbol!("type name")) else {
            return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
        };

        let generics = parse_generic_param_list(p);

        let body = 'body: {
            if match_punct(punct!('=')).expect(p).is_some() {
                let body = Box::new(parse_ty(p));

                break 'body AstItemTypeAliasBody::Equals(body);
            }

            if match_punct(punct!(':')).expect(p).is_some() {
                let body = Box::new(parse_trait_clause_list(p));

                break 'body AstItemTypeAliasBody::Inherits(body);
            };

            AstItemTypeAliasBody::Error(p.stuck().error())
        };

        if match_punct(punct!(';')).expect(p).is_none() {
            p.stuck().ignore_not_in_loop();
        }

        return Some(AstItemInline::TypeAlias(AstItemTypeAlias {
            name,
            generics,
            body,
            base: make_base(p),
        }));
    }

    if match_kw(kw!("trait")).expect(p).is_some() {
        let Some(name) = match_ident().expect_to_parse(p, symbol!("trait name")) else {
            return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
        };

        let generics = parse_generic_param_list(p);
        let inherits = match_punct(punct!(':'))
            .expect(p)
            .map(|_| parse_trait_clause_list(p));

        let body = parse_item_container(p);

        return Some(AstItemInline::Trait(AstItemTrait {
            name,
            generics,
            inherits,
            body,
            base: make_base(p),
        }));
    }

    if match_kw(kw!("impl")).expect(p).is_some() {
        let generics = parse_generic_param_list(p);

        let first_ty = parse_ty(p);
        let second_ty = match_kw(kw!("for"))
            .expect(p)
            .is_some()
            .then(|| parse_ty(p));

        let body = parse_item_container(p);

        return Some(AstItemInline::Impl(AstItemImpl {
            generics,
            first_ty,
            second_ty,
            body,
            base: make_base(p),
        }));
    }

    if match_kw(kw!("use")).expect(p).is_some() {
        let Some(path) = parse_tree_path(p) else {
            return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
        };

        if match_punct(punct!(';')).expect(p).is_none() {
            p.stuck().ignore_not_in_loop();
        }

        return Some(AstItemInline::Use(AstItemUse {
            path,
            base: make_base(p),
        }));
    }

    if match_kw(kw!("struct")).expect(p).is_some() {
        let Some(name) = match_ident().expect_to_parse(p, symbol!("struct name")) else {
            return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
        };

        let generics = parse_generic_param_list(p);
        let kind = parse_struct_kind(p);

        if kind.needs_semi() && match_punct(punct!(';')).expect(p).is_none() {
            p.stuck().ignore_not_in_loop();
        }

        return Some(AstItemInline::Struct(AstItemStruct {
            base: make_base(p),
            name,
            generics,
            kind,
        }));
    }

    if match_kw(kw!("enum")).expect(p).is_some() {
        let Some(name) = match_ident().expect_to_parse(p, symbol!("enum name")) else {
            return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
        };

        let generics = parse_generic_param_list(p);

        let Some(group) = match_group(GroupDelimiter::Brace).expect(p) else {
            return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
        };

        let variants = parse_comma_group(&mut p.enter(&group), |p| {
            let start = p.next_span();

            let Some(name) = match_ident().expect(p) else {
                return Err(p.stuck().error());
            };

            let kind = parse_struct_kind(p);

            Ok(AstEnumVariant {
                span: start.to(p.prev_span()),
                name,
                kind,
            })
        })
        .elems
        .into_iter()
        .filter_map(Result::ok)
        .collect();

        return Some(AstItemInline::Enum(AstItemEnum {
            base: make_base(p),
            name,
            generics,
            variants,
        }));
    }

    match parse_func_def(p) {
        Ok(Some(def)) => {
            return Some(AstItemInline::Fn(AstItemFn {
                base: make_base(p),
                def,
            }));
        }
        Ok(None) => {
            // (fallthrough)
        }
        Err(error) => {
            return Some(AstItemInline::Error(make_base(p), error));
        }
    }

    if !uncommitted {
        return Some(AstItemInline::Error(make_base(p), p.stuck().error()));
    }

    None
}

pub fn parse_struct_kind(p: P) -> AstStructKind {
    if let Some(paren) = match_group(GroupDelimiter::Paren).expect(p) {
        let fields = parse_comma_group(&mut p.enter(&paren), |p| {
            let start = p.next_span();
            let vis = parse_visibility(p);
            let ty = parse_ty(p);

            AstStructAnonField {
                span: start.to(p.prev_span()),
                vis,
                ty,
            }
        });

        return AstStructKind::Tuple(fields.elems);
    }

    if let Some(paren) = match_group(GroupDelimiter::Brace).expect(p) {
        let fields = parse_comma_group(&mut p.enter(&paren), |p| {
            let start = p.next_span();

            let vis = parse_visibility(p);

            let Some(name) = match_ident().expect(p) else {
                p.stuck().ignore_not_in_loop();
                return None;
            };

            if match_punct(punct!(':')).expect(p).is_none() {
                p.stuck().ignore_not_in_loop();
                return None;
            }

            let ty = parse_ty(p);

            Some(AstStructNamedField {
                span: start.to(p.prev_span()),
                vis,
                name,
                ty,
            })
        });

        let fields = fields.elems.into_iter().flatten().collect::<Vec<_>>();

        return AstStructKind::Struct(fields);
    }

    AstStructKind::Unit
}
