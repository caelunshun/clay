use crate::{
    semantic::{
        analysis::typeck::infra::confirm::BodyCtxtConfirmState,
        infer::{ClauseCx, ClauseImportEnv, HrtbUniverse, UnifyCxMode},
    },
    syntax::{
        defs::{DefIdWrapper, FnId, fn_thir},
        func::{HirLabelledBlock, HirLocal, ThirBody},
        types::{InferTyVarSourceInfo, Ty},
    },
};
use balsa::{Obj, ObjBuilder, Session, split_query};
use clay_core::FastHashMap;
use salsa::Database;

// === Driver === //

split_query! {
    impl fn_thir = fn(db: &dyn Database, id: FnId) -> Option<ThirBody> {
        Session::acquire(db, |s| type_check_function(s, id))
    }
}

fn type_check_function(s: &Session, def: FnId) -> Option<ThirBody> {
    // Setup a `ClauseCx` for signature validation.
    {
        let mut ccx = ClauseCx::new(s, def.as_def_id(), UnifyCxMode::RegionAware);
        let env_sig = ccx.universal_env_for_fn_def(def);

        // WF-check the signature.
        self.visit_generic_binder(&mut ccx, &env_sig, def.r(s).generics);

        for arg in def.r(s).args.r(s) {
            ccx.import_here(&env_sig, arg.ty);
        }

        ccx.import_here(&env_sig, *def.r(s).ret_ty);

        ccx.verify();
    }

    // Check the body
    let mut ccx = ClauseCx::new(s, def.as_def_id(), UnifyCxMode::RegionBlind);
    let env_sig = ccx.universal_env_for_fn_def(def);

    let body = def.hir(s)?;

    let thir_builder = ObjBuilder::new(s, "THIR", 0);
    let mut bcx = BodyCtxt::new(&mut ccx, def, &env_sig, &thir_builder);

    for arg in def.r(s).args.r(s) {
        let env = bcx.import_env;
        let ascription = bcx.ccx_mut().import_elsewhere(env, arg.ty);

        bcx.check_pat_demand(arg.pat, ascription, None);
    }

    bcx.check_expr_demand(body, bcx.return_ty)
        .ignore_divergence();

    bcx.begin_confirmation();

    let arg_pats = def
        .r(s)
        .args
        .r(s)
        .iter()
        .map(|arg| bcx.confirm_thir_pat_outer(arg.pat))
        .collect::<Vec<_>>();

    let body = bcx.confirm_thir_expr_post(body);

    drop(bcx);

    ccx.verify();

    Some(ThirBody {
        arg_pats,
        expr: body,
    })
}

// === BodyCtxt === //

pub(super) struct BodyCtxt<'a, 'sess> {
    pub ccx: &'a mut ClauseCx<'sess>,
    pub def: Obj<FnDef>,
    pub import_env: &'a ClauseImportEnv,
    pub local_types: FastHashMap<Obj<HirLocal>, Ty>,
    pub block_break_demands: FastHashMap<HirLabelledBlock, Option<Ty>>,
    pub confirm_state: BodyCtxtConfirmState<'a, 'sess>,
    pub thir_builder: &'a ObjBuilder<'sess>,
    pub return_ty: Ty,
}

impl<'a, 'sess> BodyCtxt<'a, 'sess> {
    pub fn new(
        ccx: &'a mut ClauseCx<'sess>,
        def: Obj<FnDef>,
        import_env: &'a ClauseImportEnv,
        thir_builder: &'a ObjBuilder<'sess>,
    ) -> Self {
        let s = ccx.session();

        let return_ty = ccx.import_elsewhere(import_env, *def.r(s).ret_ty);

        Self {
            ccx,
            def,
            import_env,
            local_types: FastHashMap::default(),
            block_break_demands: FastHashMap::default(),
            confirm_state: BodyCtxtConfirmState::default(),
            thir_builder,
            return_ty,
        }
    }

    pub fn session(&self) -> &'sess Session {
        self.ccx.session()
    }

    pub fn lang_items(&self) -> &'sess LangItems {
        self.ccx().lang_items()
    }

    pub fn thir_builder(&self) -> &'a ObjBuilder<'sess> {
        self.thir_builder
    }

    pub fn item(&self) -> Obj<Item> {
        let s = self.session();
        self.def.r(s).owner.as_item(s)
    }

    pub fn ccx(&self) -> &ClauseCx<'sess> {
        self.ccx
    }

    pub fn ccx_mut(&mut self) -> &mut ClauseCx<'sess> {
        self.ccx
    }

    pub fn type_of_local(&mut self, local: Obj<HirLocal>) -> Ty {
        let s = self.session();

        *self.local_types.entry(local).or_insert_with(|| {
            self.ccx.fresh_ty_infer(
                HrtbUniverse::ROOT,
                InferTyVarSourceInfo::Local {
                    name: local.r(s).name,
                },
            )
        })
    }
}
