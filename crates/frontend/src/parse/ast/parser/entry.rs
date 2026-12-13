use crate::parse::{
    ast::{AstItemModuleContents, item::parse_mod_contents},
    token::{TokenCursor, TokenGroup, TokenParser},
};

pub type P<'db, 'a, 'g> = &'a mut TokenParser<'db, 'g>;
pub type C<'db, 'a, 'g> = &'a mut TokenCursor<'db, 'g>;

pub fn parse_file(tokens: &TokenGroup<'db>) -> AstItemModuleContents<'db> {
    let mut p = TokenParser::new(tokens);

    parse_mod_contents(&mut p)
}
