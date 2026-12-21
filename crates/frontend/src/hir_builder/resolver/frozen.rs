use crate::{
    base::Symbol,
    hir_builder::resolver::{BaseModuleTree, PathModuleTree, VisibilityModuleTree},
    syntax::defs2::{DefId, DefIdDisamb, DefLink, DefSingleChild, DefSingleChildKind},
};
use balsa::Session;

#[derive(Copy, Clone)]
pub struct FrozenModuleTree<'a>(pub &'a Session);

impl BaseModuleTree for FrozenModuleTree<'_> {
    type Def = DefId;

    fn disamb(&mut self, def: Self::Def) -> DefIdDisamb {
        def.disamb(self.0.db())
    }

    fn display_path(&mut self, def: Self::Def) -> String {
        // TODO
        format!("{def:?}")
    }

    fn direct_parent(&mut self, def: Self::Def) -> Option<Self::Def> {
        def.parent(self.0.db())
    }

    fn krate_root(&mut self, def: Self::Def) -> Self::Def {
        let db = self.0.db();
        **def.krate(db).root(db)
    }

    fn prelude_root(&mut self, def: Self::Def) -> Self::Def {
        let db = self.0.db();
        **def.krate(db).prelude(db)
    }
}

impl VisibilityModuleTree for FrozenModuleTree<'_> {
    fn direct_module_child(&mut self, def: Self::Def, name: Symbol) -> Option<Self::Def> {
        def.single_child(self.0.db(), name)
            .filter(|child| child.kind == DefSingleChildKind::Owned)
            .map(|child| child.link.target)
    }
}

impl PathModuleTree for FrozenModuleTree<'_> {
    fn single_child(&mut self, def: Self::Def, name: Symbol) -> Option<DefSingleChild<Self::Def>> {
        def.single_child(self.0.db(), name)
    }

    fn glob_child_count(&mut self, def: Self::Def) -> usize {
        def.glob_children(self.0.db()).len()
    }

    fn glob_child(&mut self, def: Self::Def, idx: usize) -> Option<DefLink<Self::Def>> {
        Some(def.glob_children(self.0.db())[idx])
    }
}
