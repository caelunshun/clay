use crate::{
    bool_enum,
    semantic::{
        analysis::TyCtxt,
        infer::{ClauseCx, ClauseImportEnv, UnifyCxMode},
        syntax::{FnDef, MirOperandMode, SigTy, SigTyKind},
    },
    utils::salsa::{ListIntern as _, ValueIntern as _},
};
use balsa::{Obj, Session};

bool_enum! {
    pub enum CanOmitDrop {
        true => Yes;
        false => No;
    }
}

pub struct TraitCache<'db, 'a> {
    ccx: ClauseCx<'db, 'a>,
    env: ClauseImportEnv<'db>,
}

impl<'db, 'a> TraitCache<'db, 'a> {
    pub fn new(tcx: &'a TyCtxt<'db, 'a>, def: Obj<'db, FnDef<'db>>) -> Self {
        let mut ccx = ClauseCx::new(tcx, UnifyCxMode::RegionBlind);

        let env = ccx.universal_env_for_fn_def(def);

        Self { ccx, env }
    }

    pub fn session(&self) -> &'db Session {
        self.ccx.session()
    }

    pub fn operand_mode(&mut self, ty: SigTy<'db>) -> MirOperandMode {
        // TODO
        MirOperandMode::Move
    }

    pub fn can_omit_drop(&mut self, ty: SigTy<'db>) -> CanOmitDrop {
        let s = self.session();

        match &ty.r(s).kind {
            SigTyKind::Tuple(ty) => {
                if ty.r(s).is_empty() {
                    return CanOmitDrop::Yes;
                }
            }
            _ => {
                // (fallthrough)
            }
        }

        CanOmitDrop::No
    }
}
