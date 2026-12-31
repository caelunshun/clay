use crate::{
    flags,
    semantic::analysis::borrowck::scopes::{MirScopedBuilder, RawMirScopedBuilder, TraitCache},
    syntax::{
        defs::{FnId, fn_mir},
        func::{
            MirBody, MirLocal, MirLocalIdx, MirPlace, MirPrettyFmt, MirRvalue, MirScopeIdx,
            MirSourceInfo, ThirBody, ThirExpr, ThirLocal,
        },
    },
};
use balsa::{Obj, Session, split_query};
use clay_core::FastHashMap;
use salsa::Database;

split_query! {
    impl fn_mir = fn(db: &dyn Database, def: FnId) -> Option<MirBody> {
        Session::acquire(db, |s| {
            let body = def.thir(s)?;

            let mut build_cx = MirFromThirCtx::new(s, def);
            build_cx.lower_fn(body);
            let body = build_cx.finish();

            if flags::should_print_mir_scopes() {
                println!("{}", MirPrettyFmt::new(s, &body).flat_body());
            }

            Some(body)
        })
    }
}

pub struct MirFromThirCtx<'sess> {
    pub session: &'sess Session,
    pub def: FnId,
    pub raw_builder: RawMirScopedBuilder<'sess>,
    pub trait_cache: TraitCache<'sess>,
    pub labelled_scopes: FastHashMap<Obj<ThirExpr>, LabelledScope>,
    pub thir_locals: FastHashMap<Obj<ThirLocal>, MirLocalIdx>,
}

impl<'sess> MirScopedBuilder<'sess> for MirFromThirCtx<'sess> {
    fn raw_builder(&mut self) -> &mut RawMirScopedBuilder<'sess> {
        &mut self.raw_builder
    }

    fn trait_cache(&mut self) -> &mut TraitCache<'sess> {
        &mut self.trait_cache
    }
}

#[derive(Debug, Clone)]
pub enum MirRvalueOrPlace {
    Rvalue(MirRvalue),
    Place(MirPlace),
}

#[derive(Copy, Clone)]
pub struct LabelledScope {
    pub scope: MirScopeIdx,
    pub out_place: MirPlace,
}

impl<'sess> MirFromThirCtx<'sess> {
    pub fn new(s: &'sess Session, def: FnId) -> Self {
        let mut this = Self {
            session: s,
            def,
            raw_builder: RawMirScopedBuilder::new(s),
            trait_cache: TraitCache::new(s, def),
            labelled_scopes: FastHashMap::default(),
            thir_locals: FastHashMap::default(),
        };

        let def_sig = def.sig(s);

        let body = this.raw_builder.body_mut();

        body.arg_count = def_sig.inputs.len() as u32;
        body.locals.push(MirLocal { ty: def_sig.output });

        for arg in &def_sig.inputs {
            this.push_local(MirScopeIdx::ENTRY, MirLocal { ty: arg.ty });
        }

        this
    }

    pub fn session(&self) -> &'sess Session {
        self.session
    }

    pub fn lower_fn(&mut self, body: &ThirBody) {
        let s = self.session();

        let scope = MirScopeIdx::ENTRY;

        for (idx, (hir_arg, thir_pat)) in self
            .def
            .sig(s)
            .inputs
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

    pub fn finish(mut self) -> MirBody {
        let s = self.session();

        self.raw_builder
            .finish(self.trait_cache.can_omit_drop(self.def.sig(s).output))
    }
}
