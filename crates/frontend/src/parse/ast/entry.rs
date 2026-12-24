use crate::{
    parse::{
        ast::item::parse_item_container,
        utils::{TokenCursor, TokenParser},
    },
    syntax::ast::{AstItemContainer, TokenGroup},
};

pub type P<'a, 'g> = &'a mut TokenParser<'g>;
pub type C<'a, 'g> = &'a mut TokenCursor<'g>;

pub fn parse_file(tokens: &TokenGroup) -> AstItemContainer {
    let mut p = TokenParser::new(tokens);

    parse_item_container(&mut p)
}
