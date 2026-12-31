use crate::{
    bool_enum,
    semantic::infer::{ClauseCx, ClauseImportEnv, UnifyCxMode},
    syntax::{
        defs::{DefIdWrapper, FnId},
        func::MirOperandMode,
        types::{SigTy, SigTyKind},
    },
    utils::salsa::{ListIntern as _, ValueIntern as _},
};
use balsa::Session;

bool_enum! {
    pub enum CanOmitDrop {
        true => Yes;
        false => No;
    }
}

pub struct TraitCache<'sess> {
    ccx: ClauseCx<'sess>,
    env: ClauseImportEnv,
}

impl<'sess> TraitCache<'sess> {
    pub fn new(s: &'sess Session, def: FnId) -> Self {
        let mut ccx = ClauseCx::new(s, def.as_def_id(), UnifyCxMode::RegionBlind);

        let env = ccx.universal_env_for_fn_def(def);

        Self { ccx, env }
    }

    pub fn session(&self) -> &'sess Session {
        self.ccx.session()
    }

    pub fn operand_mode(&mut self, ty: SigTy) -> MirOperandMode {
        // TODO
        MirOperandMode::Move
    }

    pub fn can_omit_drop(&mut self, ty: SigTy) -> CanOmitDrop {
        let s = self.session();

        // TODO
        match &ty.r(s).kind {
            SigTyKind::Tuple(ty) if ty.r(s).is_empty() => CanOmitDrop::Yes,
            _ => CanOmitDrop::No,
        }
    }
}
