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

pub struct TraitCache< 'a> {
    ccx: ClauseCx< 'a>,
    env: ClauseImportEnv,
}

impl< 'a> TraitCache< 'a> {
    pub fn new(tcx: &'a TyCtxt< 'a>, def: Obj< FnDef>) -> Self {
        let mut ccx = ClauseCx::new(tcx, UnifyCxMode::RegionBlind);

        let env = ccx.universal_env_for_fn_def(def);

        Self { ccx, env }
    }

    pub fn session(&self) -> &Session {
        self.ccx.session()
    }

    pub fn operand_mode(&mut self, ty: SigTy) -> MirOperandMode {
        // TODO
        MirOperandMode::Move
    }

    pub fn can_omit_drop(&mut self, ty: SigTy) -> CanOmitDrop {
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
