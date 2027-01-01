use crate::{
    hir_builder::resolver::{BaseModuleTree, FrozenModuleTree, PathFmtMode, PathFmtOpts},
    syntax::{
        defs::{DefId, DefIdUpcast, GenericOwnerId},
        types::GenericBinder,
    },
};
use balsa::{Obj, Session};
use salsa::Database;
use std::fmt;

pub trait DefIdPathExt: DefIdUpcast<DefId> {
    fn path_into(
        self,
        f: &mut (impl ?Sized + fmt::Write),
        s: &Session,
        opts: PathFmtOpts<DefId>,
    ) -> fmt::Result {
        FrozenModuleTree(s).path_into(f, opts, self.upcast())
    }

    fn path(self, s: &Session, opts: PathFmtOpts<DefId>) -> String {
        FrozenModuleTree(s).path(opts, self.upcast())
    }

    fn bare_what_path(self, s: &Session, opts: PathFmtOpts<DefId>) -> String {
        FrozenModuleTree(s).bare_what_path(opts, self.upcast())
    }

    fn verbose_path(self, s: &Session) -> String {
        self.path(s, PathFmtMode::DEBUG_DISPLAY.to_opts(None))
    }
}

impl<T: DefIdUpcast<DefId>> DefIdPathExt for T {}

pub trait GenericOwnerExt: DefIdUpcast<GenericOwnerId> {
    fn generics(self, s: &Session) -> Obj<GenericBinder> {
        lookup_def_generics(s.db(), self.upcast())
    }
}

impl<T: DefIdUpcast<GenericOwnerId>> GenericOwnerExt for T {}

balsa::split_query! {
    pub tracked[returns(copy)] fn lookup_def_generics(
        db: &dyn Database,
        owner: GenericOwnerId,
    ) -> Obj<GenericBinder>;
}
