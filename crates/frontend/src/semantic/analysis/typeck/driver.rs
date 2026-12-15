use crate::semantic::{
    analysis::{TyCtxt, typeck::infra::confirm::BodyCtxtConfirmState},
    infer::{ClauseCx, ClauseImportEnv, HrtbUniverse, UnifyCxMode},
    syntax::{
        FnDef, HirLabelledBlock, HirLocal, InferTyVarSourceInfo, Item, LangItems, ThirBody, Ty,
    },
};
use balsa::{LateInit, Obj, ObjBuilder, Session};
use clay_core::FastHashMap;

// === Driver === //

impl<'db> TyCtxt<'db, '_> {
    pub fn type_check_function(&self, def: Obj<'db, FnDef<'db>>) {
        let s = self.session();

        // Setup a `ClauseCx` for signature validation.
        {
            let mut ccx = ClauseCx::new(self, UnifyCxMode::RegionAware);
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
        let mut ccx = ClauseCx::new(self, UnifyCxMode::RegionBlind);
        let env_sig = ccx.universal_env_for_fn_def(def);

        let Some(body) = *def.r(s).hir_body else {
            LateInit::init(s, &def.r(s).thir_body, None);
            return;
        };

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

        LateInit::init(
            s,
            &def.r(s).thir_body,
            Some(ThirBody {
                arg_pats,
                expr: body,
            }),
        );

        drop(bcx);

        ccx.verify();
    }
}

// === BodyCtxt === //

pub(super) struct BodyCtxt<'db, 'a, 'b> {
    pub ccx: &'a mut ClauseCx<'db, 'b>,
    pub def: Obj<'db, FnDef<'db>>,
    pub import_env: &'a ClauseImportEnv<'db>,
    pub local_types: FastHashMap<Obj<'db, HirLocal<'db>>, Ty<'db>>,
    pub block_break_demands: FastHashMap<HirLabelledBlock<'db>, Option<Ty<'db>>>,
    pub confirm_state: BodyCtxtConfirmState<'db, 'a, 'b>,
    pub thir_builder: &'a ObjBuilder<'db>,
    pub return_ty: Ty<'db>,
}

impl<'db, 'a, 'b> BodyCtxt<'db, 'a, 'b> {
    pub fn new(
        ccx: &'a mut ClauseCx<'db, 'b>,
        def: Obj<'db, FnDef<'db>>,
        import_env: &'a ClauseImportEnv<'db>,
        thir_builder: &'a ObjBuilder<'db>,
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

    pub fn session(&self) -> &'db Session {
        self.ccx.session()
    }

    pub fn lang_items(&self) -> &'b LangItems<'db> {
        self.ccx().lang_items()
    }

    pub fn thir_builder(&self) -> &'a ObjBuilder<'db> {
        self.thir_builder
    }

    pub fn item(&self) -> Obj<'db, Item<'db>> {
        let s = self.session();
        self.def.r(s).owner.as_item(s)
    }

    pub fn ccx(&self) -> &ClauseCx<'db, 'b> {
        self.ccx
    }

    pub fn ccx_mut(&mut self) -> &mut ClauseCx<'db, 'b> {
        self.ccx
    }

    pub fn type_of_local(&mut self, local: Obj<'db, HirLocal<'db>>) -> Ty<'db> {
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
