use crate::{
    flags,
    semantic::{
        analysis::{
            TyCtxt,
            borrowck::scopes::{MirScopedBuilder, RawMirScopedBuilder, TraitCache},
        },
        syntax::{
            FnDef, MirBody, MirLocal, MirLocalIdx, MirPlace, MirPrettyFmt, MirRvalue, MirScopeIdx,
            MirSourceInfo, ThirBody, ThirExpr, ThirLocal,
        },
    },
};
use balsa::{LateInit, Obj, Session};
use clay_core::FastHashMap;
use salsa::SalsaValue;

impl<'db> TyCtxt<'db, '_> {
    pub fn build_function_mir(&self, def: Obj<'db, FnDef<'db>>) {
        let s = self.session();

        let Some(body) = &*def.r(s).thir_body else {
            LateInit::init(s, &def.r(s).mir_body, None);
            return;
        };

        let mut build_cx = MirFromThirCtx::new(self, def);
        build_cx.lower_fn(body);
        let body = build_cx.finish();

        if flags::should_print_mir_scopes() {
            println!("{}", MirPrettyFmt::new(s, &body).flat_body());
        }

        LateInit::init(s, &def.r(s).mir_body, Some(body));
    }
}

pub struct MirFromThirCtx<'db, 'a> {
    pub tcx: &'a TyCtxt<'db, 'a>,
    pub def: Obj<'db, FnDef<'db>>,
    pub raw_builder: RawMirScopedBuilder<'db>,
    pub trait_cache: TraitCache<'db, 'a>,
    pub labelled_scopes: FastHashMap<Obj<'db, ThirExpr<'db>>, LabelledScope<'db>>,
    pub thir_locals: FastHashMap<Obj<'db, ThirLocal<'db>>, MirLocalIdx>,
}

impl<'db, 'a> MirScopedBuilder<'db, 'a> for MirFromThirCtx<'db, 'a> {
    fn raw_builder(&mut self) -> &mut RawMirScopedBuilder<'db> {
        &mut self.raw_builder
    }

    fn trait_cache(&mut self) -> &mut TraitCache<'db, 'a> {
        &mut self.trait_cache
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub enum MirRvalueOrPlace<'db> {
    Rvalue(MirRvalue<'db>),
    Place(MirPlace<'db>),
}

#[derive(Copy, Clone, SalsaValue)]
pub struct LabelledScope<'db> {
    pub scope: MirScopeIdx,
    pub out_place: MirPlace<'db>,
}

impl<'db, 'a> MirFromThirCtx<'db, 'a> {
    pub fn new(tcx: &'a TyCtxt<'db, 'a>, def: Obj<'db, FnDef<'db>>) -> Self {
        let s = tcx.session();

        let mut this = Self {
            tcx,
            def,
            raw_builder: RawMirScopedBuilder::new(s),
            trait_cache: TraitCache::new(tcx, def),
            labelled_scopes: FastHashMap::default(),
            thir_locals: FastHashMap::default(),
        };

        let body = this.raw_builder.body_mut();

        body.arg_count = def.r(s).args.r(s).len() as u32;
        body.locals.push(MirLocal {
            ty: *def.r(s).ret_ty,
        });

        for arg in def.r(s).args.r(s) {
            this.push_local(MirScopeIdx::ENTRY, MirLocal { ty: arg.ty });
        }

        this
    }

    pub fn session(&self) -> &'db Session {
        self.tcx.session()
    }

    pub fn lower_fn(&mut self, body: &ThirBody<'db>) {
        let s = self.session();

        let scope = MirScopeIdx::ENTRY;

        for (idx, (hir_arg, thir_pat)) in self
            .def
            .r(s)
            .args
            .r(s)
            .iter()
            .zip(body.arg_pats.iter())
            .enumerate()
        {
            self.lower_fn_arg(
                hir_arg.span,
                scope,
                *thir_pat,
                MirPlace::new_root(s, MirLocalIdx::from_usize(1 + idx)),
            );
        }

        self.lower_expr_place(
            scope,
            body.expr,
            Some(MirPlace::new_root(s, MirLocalIdx::RETURN)),
        );

        self.push_return(scope, MirSourceInfo::BlockFallthrough);
    }

    pub fn finish(mut self) -> MirBody<'db> {
        let s = self.session();

        self.raw_builder
            .finish(self.trait_cache.can_omit_drop(*self.def.r(s).ret_ty))
    }
}
