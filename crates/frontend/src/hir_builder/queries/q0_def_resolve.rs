use crate::{
    base::Symbol,
    hir_builder::resolver::ModuleTreeBuilder,
    syntax::{ast::AstItemModuleContents, defs2::CrateId},
};
use balsa::Session;
use salsa::Database;

#[salsa::tracked(no_lifetime)]
pub struct AstModuleNoEqWrapper {
    #[tracked]
    #[no_eq]
    pub ast: AstItemModuleContents,
}

#[salsa::tracked(no_eq)]
pub fn resolve_ast_to_crate(
    db: &dyn Database,
    crate_name: Symbol,
    module_root: AstModuleNoEqWrapper,
) -> CrateId {
    Session::acquire(db, |s| {
        let mut builder = ModuleTreeBuilder::new(s);
        let module_root = module_root.ast(s.db());

        builder.finish(crate_name)
    })
}
