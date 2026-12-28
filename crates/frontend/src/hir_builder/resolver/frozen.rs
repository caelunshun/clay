use crate::{
    base::Symbol,
    hir_builder::resolver::{BaseModuleTree, PathModuleTree, VisibilityModuleTree},
    syntax::defs2::{DefId, DefIdDisamb, DefLink, DefSingleChild, DefSingleChildKind},
    utils::iter::{CxIterator, IterIgnoreContextExt},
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

impl<'a> FrozenModuleTree<'a> {
    pub fn single_children_iter(
        self,
        def: DefId,
    ) -> impl Iterator<Item = (Symbol, DefSingleChild<DefId>)> + use<'a> {
        def.single_children(self.0.db())
            .iter()
            .map(|(&k, &v)| (k, v))
    }

    pub fn glob_children_iter(self, def: DefId) -> impl Iterator<Item = DefLink<DefId>> + use<'a> {
        def.glob_children(self.0.db()).iter().copied()
    }
}

impl<'a> PathModuleTree for FrozenModuleTree<'a> {
    fn single_child(&mut self, def: Self::Def, name: Symbol) -> Option<DefSingleChild<Self::Def>> {
        def.single_child(self.0.db(), name)
    }

    fn single_children(
        &mut self,
        def: Self::Def,
    ) -> impl CxIterator<Self, Item = (Symbol, DefSingleChild<Self::Def>)> + use<'a> {
        self.single_children_iter(def).ignore_context()
    }

    fn glob_children(
        &mut self,
        def: Self::Def,
    ) -> impl CxIterator<Self, Item = DefLink<Self::Def>> + use<'a> {
        self.glob_children_iter(def).ignore_context()
    }
}
