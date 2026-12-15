use crate::{
    base::ErrorGuaranteed,
    parse::{
        ast::{
            AstAttribute,
            utils::{match_eos, match_str_lit},
        },
        token::TokenParser,
        utils::Matcher as _,
    },
    semantic::{
        lower::{
            entry::IntraItemLowerCtxt,
            modules::{FrozenModuleResolver, PathResolver},
        },
        syntax::{Attribute, AttributeKind, EarlyAttrLang, Item},
    },
    symbol,
};
use balsa::{LateInit, Obj, ObjPointee as _};

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn lower_item_attributes<'ast>(
        &mut self,
        item: Obj<'db, Item<'db>>,
        attrs: impl IntoIterator<Item = &'ast AstAttribute<'db>>,
    ) where
        'db: 'ast,
    {
        let s = self.session;

        let attrs = attrs
            .into_iter()
            .map(|ast| self.lower_attribute(ast))
            .filter_map(Result::ok)
            .collect::<Vec<_>>();

        LateInit::init(s, &item.r(s).attrs, attrs);
    }

    pub fn lower_attribute(
        &mut self,
        ast: &AstAttribute<'db>,
    ) -> Result<Obj<'db, Attribute<'db>>, ErrorGuaranteed> {
        let s = self.session;
        let hir_builder = self.hir_builder;

        let mut resolver = FrozenModuleResolver(s);

        let err = match resolver.try_resolve_bare_path(self.root, self.scope, &ast.path) {
            Ok(item) => {
                todo!()
            }
            Err(err) => err,
        };

        match self.lower_early_attribute(ast) {
            Ok(Some(kind)) => Ok(Attribute {
                span: ast.span,
                kind,
            }
            .alloc_obj(hir_builder)),
            Ok(None) => Err(err.emit(&resolver)),
            Err(err) => Err(err),
        }
    }

    fn lower_early_attribute(
        &mut self,
        attr: &AstAttribute<'db>,
    ) -> Result<Option<AttributeKind<'db>>, ErrorGuaranteed> {
        let s = self.session;

        if attr.path.as_symbol() == Some(symbol!(s, "lang")) {
            return self
                .lower_early_attribute_lang(attr)
                .map(AttributeKind::Lang)
                .map(Some);
        }

        Ok(None)
    }

    fn lower_early_attribute_lang(
        &mut self,
        attr: &AstAttribute<'db>,
    ) -> Result<EarlyAttrLang<'db>, ErrorGuaranteed> {
        let mut p = TokenParser::new(&attr.params);
        let p = &mut p;

        let Some(id) = match_str_lit().expect(p) else {
            return Err(p.stuck().error());
        };

        if !match_eos(p) {
            p.stuck().ignore_not_in_loop();
        }

        Ok(EarlyAttrLang { name: id.value })
    }
}
