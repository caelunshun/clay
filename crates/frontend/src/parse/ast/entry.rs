use crate::{
    parse::{
        ast::item::parse_mod_contents,
        utils::{TokenCursor, TokenParser},
    },
    syntax::ast::{AstItemModuleContents, TokenGroup},
};

pub type P<'a, 'g> = &'a mut TokenParser<'g>;
pub type C<'a, 'g> = &'a mut TokenCursor<'g>;

pub fn parse_file(tokens: &TokenGroup) -> AstItemModuleContents {
    let mut p = TokenParser::new(tokens);

    parse_mod_contents(&mut p)
}
