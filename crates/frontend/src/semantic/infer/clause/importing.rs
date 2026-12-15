use crate::{
    base::{Diag, ErrorGuaranteed, LeafDiag, Span},
    semantic::{
        infer::{
            ClauseCx, ClauseFuel, HrtbInferParamNotValid, HrtbInferParamNotValidKind, HrtbUniverse,
            HrtbUniverseInfo, ImportError, InstantiateHrtbInferError,
            InstantiateHrtbUniversalError, MultiPromise, MultiPromiseBuilder, MultiPromiseValue,
            PromiseValue, TraitSpecResolutionError,
        },
        lower::generics::normalize_positional_generic_arity,
        syntax::{
            AdtInstance, AnyGeneric, DebruijnMap, DebruijnTop, DynSiteIdx, FnInstance,
            FnInstanceInner, FnOwner, GenericBinder, HrtbBinder, HrtbDebruijnDef,
            HrtbDebruijnDefList, HrtbProjection, InferTyVarSourceInfo, Re, RegionGeneric,
            RelationMode, SigAdtInstance, SigFnInstance, SigFnOwner, SigGenericList, SigHrtbBinder,
            SigProjectType, SigRe, SigReKind, SigTraitClause, SigTraitClauseKind,
            SigTraitClauseList, SigTraitInstance, SigTraitParamKind, SigTraitSpec, SigTy,
            SigTyKind, SigTyList, SigTyOrRe, SigTyOrReList, TraitClause, TraitClauseList,
            TraitInstance, TraitParam, TraitSpec, Ty, TyFolder, TyFolderInfallibleExt, TyKind,
            TyList, TyOrRe, TyOrReKind, TyOrReList, TypeAliasItem, TypeGeneric,
            UniversalReVarSourceInfo, UniversalTy, UniversalTyProj, UniversalTyRoot,
            UniversalTyRootSourceInfo,
        },
    },
    typed_joiner,
    utils::salsa::{ListIntern, ListInternExt, ValueIntern as _, ValueInternExt as _},
};
use balsa::{LateInit, Obj, Session};
use clay_core::FastHashMap;
use hashbrown::hash_map;
use salsa::SalsaValue;
use smallvec::SmallVec;
use std::{convert::Infallible, mem};

// === Environment === //

const SMALL_CAP: usize = 2;

#[derive(Debug, Clone, SalsaValue)]
pub struct ClauseImportEnv<'db> {
    _private: (),
    pub self_ty: Option<Ty<'db>>,
    pub generics: SmallVec<[GenericSubst<'db>; SMALL_CAP]>,
    pub dyn_sites: SmallVec<[UniversalTyRoot; SMALL_CAP]>,
}

impl<'db> ClauseImportEnv<'db> {
    pub fn new(
        self_ty: Option<Ty<'db>>,
        substs: impl IntoIterator<Item = GenericSubst<'db>>,
    ) -> Self {
        Self {
            _private: (),
            self_ty,
            generics: substs.into_iter().collect(),
            dyn_sites: SmallVec::new(),
        }
    }

    pub fn push_generics(&mut self, subst: GenericSubst<'db>) {
        self.generics.push(subst);
    }

    pub fn with_generics(mut self, subst: GenericSubst<'db>) -> Self {
        self.push_generics(subst);
        self
    }

    pub fn set_dyn_sites(&mut self, sites: impl IntoIterator<Item = UniversalTyRoot>) {
        self.dyn_sites = SmallVec::from_iter(sites);
    }

    pub fn with_dyn_sites(mut self, sites: impl IntoIterator<Item = UniversalTyRoot>) -> Self {
        self.set_dyn_sites(sites);
        self
    }

    pub fn unwrap_self_ty(&self) -> Ty<'db> {
        self.self_ty.expect("no self type specified")
    }

    pub fn lookup_generic(&self, s: &'db Session, generic: AnyGeneric<'db>) -> TyOrRe<'db> {
        let pos = generic.binder(s);

        let binder = self
            .generics
            .iter()
            .find(|v| v.binder == pos.def)
            .unwrap_or_else(|| {
                panic!("no substitutions provided for signature generic {generic:?}")
            });

        binder.substs.r(s)[pos.idx as usize]
    }

    pub fn lookup_re(&self, s: &'db Session, generic: Obj<'db, RegionGeneric<'db>>) -> Re {
        self.lookup_generic(s, AnyGeneric::Re(generic)).unwrap_re()
    }

    pub fn lookup_ty(&self, s: &'db Session, generic: Obj<'db, TypeGeneric<'db>>) -> Ty<'db> {
        self.lookup_generic(s, AnyGeneric::Ty(generic)).unwrap_ty()
    }

    pub fn lookup_dyn_site(&self, site: DynSiteIdx) -> UniversalTyRoot {
        self.dyn_sites[site.index()]
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct GenericSubst<'db> {
    _private: (),
    pub binder: Obj<'db, GenericBinder<'db>>,
    pub substs: TyOrReList<'db>,
}

impl<'db> GenericSubst<'db> {
    pub fn new(binder: Obj<'db, GenericBinder<'db>>, substs: TyOrReList<'db>) -> Self {
        Self {
            _private: (),
            binder,
            substs,
        }
    }
}

// === SigImporter === //

pub type ImportPromise<'db, T> = MultiPromiseValue<'db, T, ImportError<'db>>;

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum ImportWfMode {
    ReportHere,
    ReportElsewhere,
}

impl ImportWfMode {
    pub fn do_wf(self) -> bool {
        matches!(self, Self::ReportHere)
    }
}

impl<'db, 'a> ClauseCx<'db, 'a> {
    pub fn importer(
        &mut self,
        fuel: ClauseFuel,
        universe: HrtbUniverse,
        env: ClauseImportEnv<'db>,
        wf_mode: ImportWfMode,
    ) -> SigImporter<'db, '_, 'a> {
        SigImporter {
            ccx: self,
            fuel,
            opts: SigImporterOpts {
                universe,
                env,
                wf_mode,
                // We're not in a binder.
                defer_project_in_binder: false,
            },
            reentrant_aliases: FastHashMap::default(),
            hrtb_substs: DebruijnMap::default(),
        }
    }

    pub fn importer_here(&mut self, env: &ClauseImportEnv<'db>) -> SigImporter<'db, '_, 'a> {
        self.importer(
            ClauseFuel::new(),
            HrtbUniverse::ROOT,
            env.clone(),
            ImportWfMode::ReportHere,
        )
    }

    pub fn importer_elsewhere(&mut self, env: &ClauseImportEnv<'db>) -> SigImporter<'db, '_, 'a> {
        self.importer(
            ClauseFuel::new(),
            HrtbUniverse::ROOT,
            env.clone(),
            ImportWfMode::ReportElsewhere,
        )
    }

    pub fn import_here<I: SigImportable<'db, 'a>>(
        &mut self,
        env: &ClauseImportEnv<'db>,
        target: I,
    ) -> I::Output {
        self.importer_here(env).import(target).report_loud()
    }

    pub fn import_elsewhere<I: SigImportable<'db, 'a>>(
        &mut self,
        env: &ClauseImportEnv<'db>,
        target: I,
    ) -> I::Output {
        self.importer_elsewhere(env)
            .import(target)
            // We're performing this import with zero spent fuel so it should succeed *iff* the WF
            // import also succeeds.
            .report_delay_bug()
    }
}

pub trait SigImportable<'db, 'a>: Sized {
    type Output;

    fn import(
        me: Self,
        importer: &mut SigImporter<'db, '_, 'a>,
    ) -> MultiPromiseValue<'db, Self::Output, ImportError<'db>>;
}

macro_rules! impl_sig_importable {
    ( $( $method:ident: $src:ty => $dest:ty; )* ) => {$(
        impl<'db, 'a> SigImportable<'db, 'a> for $src {
            type Output = $dest;

            fn import(
                me: Self,
                importer: &mut SigImporter<'db, '_, 'a>,
            ) -> MultiPromiseValue<'db, Self::Output, ImportError<'db>> {
                importer.$method(me)
            }
        }
    )*};
}

impl_sig_importable! {
    import_ty_or_re: SigTyOrRe<'db> => TyOrRe<'db>;
    import_ty: SigTy<'db> => Ty<'db>;
    import_re: SigRe<'db> => Re;
    import_adt: SigAdtInstance<'db> => AdtInstance<'db>;
    import_fn_instance: SigFnInstance<'db> => FnInstance<'db>;
    import_fn_owner: SigFnOwner<'db> => FnOwner<'db>;
    import_trait_clause_list: SigTraitClauseList<'db> => TraitClauseList<'db>;
    import_trait_clause: SigTraitClause<'db> => TraitClause<'db>;
    import_hrtb_binder: SigHrtbBinder<'db> => HrtbBinder<'db>;
    import_trait_spec: SigTraitSpec<'db> => TraitSpec<'db>;
}

pub struct SigImporter<'db, 'a, 'b> {
    ccx: &'a mut ClauseCx<'db, 'b>,
    fuel: ClauseFuel,
    opts: SigImporterOpts<'db>,
    reentrant_aliases: FastHashMap<Obj<'db, TypeAliasItem<'db>>, ReentrantAliasState<'db>>,
    hrtb_substs: DebruijnMap<Option<TyOrRe<'db>>>,
}

#[derive(SalsaValue)]
struct SigImporterOpts<'db> {
    universe: HrtbUniverse,
    env: ClauseImportEnv<'db>,
    wf_mode: ImportWfMode,
    defer_project_in_binder: bool,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
enum ReentrantAliasState<'db> {
    WaitingForViolation,
    Violated(Span<'db>),
}

#[derive(Debug, Copy, Clone)]
pub enum FixArity {
    Normalize,
    AssumeCorrect,
}

impl FixArity {
    pub fn should_fix(self) -> bool {
        matches!(self, Self::Normalize)
    }
}

/// Types
impl<'db, 'a, 'b> SigImporter<'db, 'a, 'b> {
    fn session(&self) -> &'db Session {
        self.ccx.session()
    }

    pub fn import<I: SigImportable<'db, 'b>>(&mut self, item: I) -> ImportPromise<'db, I::Output> {
        I::import(item, self)
    }

    pub fn import_ty_list(&mut self, tys: SigTyList<'db>) -> ImportPromise<'db, TyList<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let output = tys
            .r(s)
            .iter()
            .map(|ty| self.import_ty(*ty).flat_join(&mut collector))
            .intern_iter(s);

        collector.finish().and_value(output)
    }

    pub fn import_ty_or_re_list(
        &mut self,
        ty_or_res: SigTyOrReList<'db>,
    ) -> ImportPromise<'db, TyOrReList<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let output = ty_or_res
            .r(s)
            .iter()
            .map(|ty| self.import_ty_or_re(*ty).flat_join(&mut collector))
            .intern_iter(s);

        collector.finish().and_value(output)
    }

    pub fn import_ty_or_re(&mut self, ty_or_re: SigTyOrRe<'db>) -> ImportPromise<'db, TyOrRe<'db>> {
        match ty_or_re {
            SigTyOrRe::Re(re) => self.import_re(re).map_value(TyOrRe::Re),
            SigTyOrRe::Ty(ty) => self.import_ty(ty).map_value(TyOrRe::Ty),
        }
    }

    pub fn import_ty(&mut self, ty: SigTy<'db>) -> ImportPromise<'db, Ty<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let output = match ty.r(s).kind {
            // Parameterized (may require WF)
            SigTyKind::Alias(def, args) => 'output: {
                let s = self.session();

                // Import the type alias's arguments.
                let args = self
                    .import_simple_generic_args(def.r(s).generics, args, FixArity::AssumeCorrect)
                    .flat_join(&mut collector);

                // Prevent reentrant alias resolution (preorder).
                match self.reentrant_aliases.entry(def) {
                    hash_map::Entry::Occupied(entry) => {
                        let entry = entry.into_mut();

                        if matches!(entry, ReentrantAliasState::WaitingForViolation) {
                            *entry = ReentrantAliasState::Violated(ty.r(s).span.inner());
                        }

                        break 'output TyKind::Error(ErrorGuaranteed::new_unchecked()).intern(s);
                    }
                    hash_map::Entry::Vacant(entry) => {
                        entry.insert(ReentrantAliasState::WaitingForViolation);
                    }
                }

                // Import the alias's inner contents.
                let env = ClauseImportEnv::new(None, [GenericSubst::new(def.r(s).generics, args)]);

                let parent_universe = self.opts.universe.clone();
                let parent_defer_project_in_binder = self.opts.defer_project_in_binder;
                let old_opts = mem::replace(
                    &mut self.opts,
                    SigImporterOpts {
                        universe: parent_universe,
                        env,
                        // Parameters already constrained by parent WF checks.
                        wf_mode: ImportWfMode::ReportElsewhere,
                        defer_project_in_binder: parent_defer_project_in_binder,
                    },
                );

                // Subtle: we defer emission of reentrancy errors into the root context to ensure
                // that they're aren't accidentally suppressed by the delay bug.
                let body = self.import_ty(*def.r(s).body).flat_join(&mut collector);

                self.opts = old_opts;

                // Prevent reentrant alias resolution (postorder).
                // TODO: integrate with promises
                match self.reentrant_aliases.remove(&def).unwrap() {
                    ReentrantAliasState::WaitingForViolation => {
                        // (no violation occurred)
                    }
                    ReentrantAliasState::Violated(span) => {
                        let mut diag = Diag::span_err(
                            ty.r(s).span.inner(),
                            "attempted to expand recursive type alias",
                        );

                        if !ty.r(s).span.inner().eq(s, span) {
                            diag.push_child(LeafDiag::span_note(span, "reentered here"));
                        }

                        diag.emit();
                    }
                }

                body
            }
            SigTyKind::Reference(re, muta, pointee) => {
                let re = self.import_re(re).flat_join(&mut collector);
                let pointee = self.import_ty(pointee).flat_join(&mut collector);

                if self.opts.wf_mode.do_wf() {
                    self.ccx
                        .oblige_outlives(RelationMode::LhsOntoRhs, pointee, re)
                        .map(move |_ccx, error| ImportError::BadRefPointee {
                            ty,
                            error: Box::new(error),
                        })
                        .join(&mut collector);
                }

                TyKind::Reference(re, muta, pointee).intern(s)
            }
            SigTyKind::Adt(adt) => {
                TyKind::Adt(self.import_adt(adt).flat_join(&mut collector)).intern(s)
            }
            SigTyKind::Trait(re, muta, clauses) => {
                let re = self.import_re(re).flat_join(&mut collector);

                let clauses = self
                    .import_trait_clause_list(clauses)
                    .flat_join(&mut collector);

                TyKind::Trait(re, muta, clauses).intern(s)
            }
            SigTyKind::Tuple(tys) => {
                let tys = self.import_ty_list(tys).flat_join(&mut collector);

                if self.opts.wf_mode.do_wf() {
                    // TODO: sizedness checks
                }

                TyKind::Tuple(tys).intern(s)
            }

            // Unparameterized
            SigTyKind::SelfTy => self.opts.env.unwrap_self_ty(),

            SigTyKind::Generic(generic) => self.opts.env.lookup_ty(s, generic),
            SigTyKind::UsedDyn(site) => {
                TyKind::Universal(UniversalTy::Root(self.opts.env.lookup_dyn_site(site))).intern(s)
            }

            SigTyKind::Infer => self.ccx.fresh_ty_infer(
                self.opts.universe.clone(),
                InferTyVarSourceInfo::DirectlyImported {
                    span: ty.r(s).span.inner(),
                },
            ),

            SigTyKind::Simple(kind) => TyKind::Simple(kind).intern(s),

            SigTyKind::HrtbVar(idx) => match self.hrtb_substs.lookup(idx.0) {
                Some(real_subst) => real_subst.unwrap_ty(),
                None => TyKind::HrtbVar(idx).intern(s),
            },

            SigTyKind::Project(
                ty @ SigProjectType {
                    target,
                    spec,
                    assoc_span: _,
                    assoc_idx,
                },
            ) => 'output: {
                let target = self.import_ty(target).flat_join(&mut collector);

                let spec_imported = self.import_trait_spec(spec).flat_join(&mut collector);

                if self.opts.defer_project_in_binder {
                    break 'output TyKind::HrtbProjection(HrtbProjection {
                        target: target,
                        spec: spec_imported,
                        assoc_idx,
                    })
                    .intern(s);
                }

                let instance = self
                    .ccx
                    .resolve_trait_spec(self.fuel, &self.opts.universe, target, spec_imported)
                    .filter_map(move |_ccx, error| {
                        // TODO: filter if we're in no-WF mode

                        Ok(ImportError::Projection {
                            ty,
                            error: Box::new(error),
                        })
                    })
                    .join(&mut collector);

                // We don't do a `ensure_trait_instance_args_wf_no_self_obligation` here because the
                // diagnostic produced by `instantiate_trait_spec` should be enough to warn users.

                instance.params.r(s)[assoc_idx as usize].unwrap_ty()
            }
            SigTyKind::FnDef(instance) => {
                TyKind::FnDef(self.import_fn_instance(instance).flat_join(&mut collector)).intern(s)
            }

            SigTyKind::Error(err) => TyKind::Error(err).intern(s),
        };

        collector.finish().and_value(output)
    }

    pub fn import_re(&mut self, re: SigRe<'db>) -> ImportPromise<'db, Re> {
        let s = self.session();

        let output = match re.kind {
            SigReKind::Gc => Re::Gc,
            SigReKind::HrtbVar(idx) => match self.hrtb_substs.lookup(idx.0) {
                Some(real_subst) => real_subst.unwrap_re(),
                None => Re::HrtbVar(idx),
            },
            SigReKind::Infer => self.ccx.fresh_re_infer(),
            SigReKind::Generic(generic) => self.opts.env.lookup_re(s, generic),
            SigReKind::Error(err) => Re::Error(err),
        };

        PromiseValue::trivial(output)
    }

    pub fn import_adt(&mut self, adt: SigAdtInstance<'db>) -> ImportPromise<'db, AdtInstance<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let output = AdtInstance {
            def: adt.def,
            params: self
                .import_simple_generic_args(
                    adt.def.r(s).generics,
                    adt.params,
                    FixArity::AssumeCorrect,
                )
                .flat_join(&mut collector),
        };

        collector.finish().and_value(output)
    }

    pub fn import_fn_instance(
        &mut self,
        instance: SigFnInstance<'db>,
    ) -> ImportPromise<'db, FnInstance<'db>> {
        let SigFnInstance {
            span: _,
            owner,
            early_args,
        } = instance;

        let mut collector = MultiPromiseBuilder::new();

        let owner = self.import_fn_owner(owner).flat_join(&mut collector);

        let instance = self
            .import_fn_instance_from_owner(owner, early_args, FixArity::AssumeCorrect)
            .flat_join(&mut collector);

        collector.finish().and_value(instance)
    }

    pub fn import_fn_owner(&mut self, owner: SigFnOwner<'db>) -> ImportPromise<'db, FnOwner<'db>> {
        let mut collector = MultiPromiseBuilder::new();

        let owner = match owner {
            SigFnOwner::Item(def) => FnOwner::Item(def),
            SigFnOwner::Trait {
                instance,
                self_ty,
                method_idx,
            } => {
                let self_ty = self.import_ty(self_ty).flat_join(&mut collector);

                let instance = self.import_trait_spec(instance).flat_join(&mut collector);

                if self.opts.wf_mode.do_wf() {
                    self.ccx
                        .resolve_trait_spec(self.fuel, &self.opts.universe, self_ty, instance)
                        .filter_map(move |_ccx, error| {
                            // No filtering needed because we know we're in WF mode.
                            Ok(ImportError::TraitFnOwner {
                                instance,
                                self_ty,
                                method_idx,
                                error: Box::new(error),
                            })
                        })
                        .join(&mut collector);
                }

                FnOwner::Trait {
                    instance,
                    self_ty,
                    method_idx,
                }
            }
            SigFnOwner::Inherent {
                self_ty,
                block,
                method_idx,
            } => {
                let self_ty = self.import_ty(self_ty).flat_join(&mut collector);

                if self.opts.wf_mode.do_wf() {
                    self.ccx
                        .resolve_inherent_impl_block_env(
                            self.fuel,
                            &self.opts.universe,
                            block,
                            self_ty,
                        )
                        .filter_map(move |_ccx, error| {
                            Ok(ImportError::InherentBlockEnv {
                                self_ty,
                                block,
                                method_idx,
                                error: Box::new(error),
                            })
                        })
                        .join(&mut collector);
                }

                FnOwner::Inherent {
                    self_ty,
                    block,
                    method_idx,
                }
            }
            SigFnOwner::AdtCtor(ctor) => FnOwner::AdtCtor(ctor),
        };

        collector.finish().and_value(owner)
    }

    pub fn import_fn_instance_from_owner(
        &mut self,
        owner: FnOwner<'db>,
        args: Option<SigGenericList<'db>>,
        fix_arity: FixArity,
    ) -> ImportPromise<'db, FnInstance<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let early_args = args.map(|args| match owner {
            FnOwner::Item(def) => self
                .import_simple_generic_args(def.r(s).def.r(s).generics, args, fix_arity)
                .flat_join(&mut collector),
            FnOwner::Trait {
                instance,
                self_ty,
                method_idx,
            } => {
                let instance = self
                    .ccx
                    .resolve_trait_spec(self.fuel, &self.opts.universe, self_ty, instance)
                    .filter_map(move |_ccx, error| {
                        // TODO: filter if we're in no-WF mode

                        Ok(ImportError::TraitFnOwner {
                            instance,
                            self_ty,
                            method_idx,
                            error: Box::new(error),
                        })
                    })
                    .join(&mut collector);

                let instance_binder = *instance.def.r(s).generics;
                let method_def = instance.def.r(s).methods[method_idx as usize];
                let method_binder = method_def.r(s).generics;

                self.import_generic_args(method_binder, args, fix_arity, |args_imported| {
                    ClauseImportEnv::new(
                        Some(self_ty),
                        [
                            GenericSubst::new(instance_binder, instance.params),
                            GenericSubst::new(method_binder, args_imported),
                        ],
                    )
                })
                .flat_join(&mut collector)
            }
            FnOwner::Inherent {
                self_ty,
                block,
                method_idx,
            } => {
                let block_args = self
                    .ccx
                    .resolve_inherent_impl_block_env(self.fuel, &self.opts.universe, block, self_ty)
                    .filter_map(move |_ccx, error| {
                        // TODO: filter if we're in no-WF mode

                        Ok(ImportError::InherentBlockEnv {
                            self_ty,
                            block,
                            method_idx,
                            error: Box::new(error),
                        })
                    })
                    .join(&mut collector)
                    .params;

                let method_def = block.r(s).methods[method_idx as usize].unwrap();
                let method_binder = method_def.r(s).generics;

                self.import_generic_args(method_binder, args, fix_arity, |args_imported| {
                    ClauseImportEnv::new(
                        Some(self_ty),
                        [
                            GenericSubst::new(block.r(s).generics, block_args),
                            GenericSubst::new(method_binder, args_imported),
                        ],
                    )
                })
                .flat_join(&mut collector)
            }
            FnOwner::AdtCtor(ctor) => self
                .import_simple_generic_args(ctor.r(s).owner.item(s).r(s).generics, args, fix_arity)
                .flat_join(&mut collector),
        });

        collector
            .finish()
            .and_value(FnInstanceInner { owner, early_args }.intern(s))
    }

    fn import_simple_generic_args(
        &mut self,
        binder: Obj<'db, GenericBinder<'db>>,
        args: SigGenericList<'db>,
        fix_arity: FixArity,
    ) -> ImportPromise<'db, TyOrReList<'db>> {
        self.import_generic_args(binder, args, fix_arity, |args_imported| {
            ClauseImportEnv::new(None, [GenericSubst::new(binder, args_imported)])
        })
    }

    fn import_generic_args(
        &mut self,
        binder: Obj<'db, GenericBinder<'db>>,
        args: SigGenericList<'db>,
        fix_arity: FixArity,
        make_env: impl FnOnce(TyOrReList<'db>) -> ClauseImportEnv<'db>,
    ) -> ImportPromise<'db, TyOrReList<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let args = if fix_arity.should_fix() {
            normalize_positional_generic_arity(
                s,
                binder,
                None,
                args.segment_span.inner(),
                args.elems.r(s),
            )
        } else {
            debug_assert_eq!(binder.r(s).defs.len(), args.elems.r(s).len());

            args
        };

        let args_imported = self
            .import_ty_or_re_list(args.elems)
            .flat_join(&mut collector);

        if self.opts.wf_mode.do_wf() {
            let env = make_env(args_imported);

            self.ccx
                .ensure_binder_params_wf(
                    self.fuel,
                    &self.opts.universe,
                    binder,
                    env.clone(),
                    None,
                    args_imported,
                )
                .map(move |_ccx, error| ImportError::BadGenerics {
                    binder,
                    env,
                    args,
                    error: Box::new(error),
                })
                .join(&mut collector);
        }

        collector.finish().and_value(args_imported)
    }
}

/// Traits
impl<'db, 'a, 'b> SigImporter<'db, 'a, 'b> {
    // === Instance logic === //

    pub fn import_trait_instance(
        &mut self,
        instance_applies_to: Ty<'db>,
        instance: SigTraitInstance<'db>,
    ) -> ImportPromise<'db, TraitInstance<'db>> {
        let s = self.session();

        let binder = *instance.def.r(s).generics;

        self.import_generic_args(binder, instance.params, FixArity::AssumeCorrect, |args| {
            ClauseImportEnv::new(Some(instance_applies_to), [GenericSubst::new(binder, args)])
        })
        .map_value(|params| TraitInstance {
            def: instance.def,
            params,
        })
    }

    // === Spec drivers === //

    pub fn import_trait_clause_list(
        &mut self,
        clauses: SigTraitClauseList<'db>,
    ) -> ImportPromise<'db, TraitClauseList<'db>> {
        let s = self.session();

        self.import_trait_clause_list_inner(clauses.elems.r(s))
    }

    pub fn import_trait_clause(
        &mut self,
        clause: SigTraitClause<'db>,
    ) -> ImportPromise<'db, TraitClause<'db>> {
        let s = self.session();

        self.import_trait_clause_list_inner(&[clause])
            .map_value(|v| v.r(s)[0])
    }

    pub fn import_hrtb_binder(
        &mut self,
        clause: SigHrtbBinder<'db>,
    ) -> ImportPromise<'db, HrtbBinder<'db>> {
        self.import_trait_clause(SigTraitClause {
            span: clause.defs_span,
            kind: SigTraitClauseKind::Trait(clause),
        })
        .map_value(|v| {
            let TraitClause::Trait(clause) = v else {
                unreachable!()
            };

            clause
        })
    }

    pub fn import_trait_spec(
        &mut self,
        clause: SigTraitSpec<'db>,
    ) -> ImportPromise<'db, TraitSpec<'db>> {
        let s = self.session();

        self.import_hrtb_binder(SigHrtbBinder {
            defs_span: clause.span,
            defs: ListIntern::new_empty(s),
            inner: clause,
        })
        .map_value(|v| v.inner)
    }

    // === Inner === //

    fn import_trait_clause_list_inner(
        &mut self,
        clauses: &[SigTraitClause<'db>],
    ) -> ImportPromise<'db, TraitClauseList<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let wf_self_var = self.opts.wf_mode.do_wf().then(|| {
            UniversalTy::Root(self.ccx.fresh_ty_universal_root_idx(
                self.opts.universe.clone(),
                UniversalTyRootSourceInfo::WfReflexive {
                    clauses: ListIntern::new_slice(s, clauses),
                },
            ))
        });

        let wf_self_ty = wf_self_var.map(|var| TyKind::Universal(var).intern(s));

        let clauses = self
            .import_trait_clause_list_with_self_ty(wf_self_ty, clauses)
            .flat_join(&mut collector);

        if let Some(wf_self_ty) = wf_self_var {
            self.ccx
                .init_ty_universal_direct_clauses(wf_self_ty, clauses);
        }

        collector.finish().and_value(clauses)
    }

    fn import_trait_clause_list_with_self_ty(
        &mut self,
        wf_self_ty: Option<Ty<'db>>,
        clauses: &[SigTraitClause<'db>],
    ) -> ImportPromise<'db, TraitClauseList<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let clauses = clauses
            .iter()
            .map(|&clause| {
                self.import_trait_clause_with_self_ty(wf_self_ty, clause)
                    .flat_join(&mut collector)
            })
            .intern_iter(s);

        collector.finish().and_value(clauses)
    }

    fn import_trait_clause_with_self_ty(
        &mut self,
        wf_self_ty: Option<Ty<'db>>,
        clause: SigTraitClause<'db>,
    ) -> ImportPromise<'db, TraitClause<'db>> {
        match clause.kind {
            SigTraitClauseKind::Outlives(dir, rhs) => self
                .import_ty_or_re(rhs)
                .map_value(|v| TraitClause::Outlives(dir, v)),
            SigTraitClauseKind::Trait(binder) => self
                .import_hrtb_binder_with_self_ty(wf_self_ty, binder)
                .map_value(TraitClause::Trait),
        }
    }

    fn import_hrtb_binder_with_self_ty(
        &mut self,
        wf_self_ty: Option<Ty<'db>>,
        binder: SigHrtbBinder<'db>,
    ) -> ImportPromise<'db, HrtbBinder<'db>> {
        let s = self.session();

        if binder.defs.r(s).is_empty() {
            let PromiseValue {
                value: inner,
                promise: inner_promise,
            } = self.import_trait_spec_with_self_ty(wf_self_ty, binder.inner);

            return inner_promise.and_value(HrtbBinder {
                defs: ListIntern::new_empty(s),
                inner,
            });
        }

        let mut collector = MultiPromiseBuilder::new();

        if let Some(wf_self_ty) = wf_self_ty {
            self.check_hrtb_binder_wf(wf_self_ty, binder)
                .flat_join(&mut collector);
        }

        // Enter nested universe
        let parent_env = self.opts.env.clone();
        let parent_universe = self.opts.universe.clone();
        let old_opts = mem::replace(
            &mut self.opts,
            SigImporterOpts {
                universe: parent_universe,
                env: parent_env,
                // Can't push WF obligations for types involving unsubstituted HRTB variables.
                wf_mode: ImportWfMode::ReportElsewhere,
                // Can't project until this HRTB binder is alleviated.
                defer_project_in_binder: true,
            },
        );

        let binders_pushed = self.hrtb_substs.push(binder.defs.r(s).iter().map(|_| None));

        // Import everything.
        let imported_binder = HrtbBinder {
            defs: binder
                .defs
                .r(s)
                .iter()
                .map(|def| HrtbDebruijnDef {
                    span: def.span,
                    name: def.name,
                    kind: def.kind,
                    clauses: self
                        .import_trait_clause_list(def.clauses)
                        .flat_join(&mut collector),
                })
                .intern_iter(s),
            inner: self
                .import_trait_spec(binder.inner)
                .flat_join(&mut collector),
        };

        // Exit nested universe
        self.opts = old_opts;
        self.hrtb_substs.pop(binders_pushed);

        collector.finish().and_value(imported_binder)
    }

    fn check_hrtb_binder_wf(
        &mut self,
        wf_self_ty: Ty<'db>,
        binder: SigHrtbBinder<'db>,
    ) -> MultiPromise<'db, ImportError<'db>> {
        let s = self.session();

        let mut collector = MultiPromiseBuilder::new();

        let nested_universe = self.opts.universe.clone().nest(HrtbUniverseInfo {});

        // Spawn universals for each bound variable
        let hrtb_universals = binder
            .defs
            .r(s)
            .iter()
            .enumerate()
            .map(|(idx, def)| match def.kind {
                TyOrReKind::Re => TyOrRe::Re(self.ccx.fresh_re_universal(
                    UniversalReVarSourceInfo::HrtbWf {
                        binder,
                        idx: idx as u32,
                    },
                )),
                TyOrReKind::Ty => TyOrRe::Ty(self.ccx.fresh_ty_universal_root(
                    nested_universe.clone(),
                    UniversalTyRootSourceInfo::WfHrtbUniversal {
                        binder,
                        idx: idx as u32,
                    },
                )),
            })
            .collect::<Vec<_>>();

        // Enter nested universe
        let parent_env = self.opts.env.clone();
        let old_opts = mem::replace(
            &mut self.opts,
            SigImporterOpts {
                universe: nested_universe.clone(),
                env: parent_env,
                // We went through all this effort to spawn WF obligations, after all.
                wf_mode: ImportWfMode::ReportHere,
                // We want to reveal projection errors.
                defer_project_in_binder: false,
            },
        );

        let binders_pushed = self
            .hrtb_substs
            .push(hrtb_universals.iter().map(|&v| Some(v)));

        // WF-check each bound variable, initializing their corresponding universal.
        for (def, &var) in binder.defs.r(s).iter().zip(&hrtb_universals) {
            let clauses = self
                .import_trait_clause_list_with_self_ty(
                    // N.B. if we're working with a region, it is safe not to pass an `wf_self_ty` because
                    // it will never be used because we'll never try to expand an HRTB binder. It also just
                    // wouldn't make any sense to pass.
                    var.as_ty(),
                    def.clauses.elems.r(s),
                )
                .flat_join(&mut collector);

            self.ccx.init_any_universal_direct_clauses(var, clauses);
        }

        // WF-check the main body.
        let bound = self
            .import_trait_spec_with_self_ty(Some(wf_self_ty), binder.inner)
            .flat_join(&mut collector);

        self.ccx
            .oblige_covered(
                /* must_mention */
                hrtb_universals
                    .iter()
                    .filter_map(|ty_or_re| ty_or_re.as_ty())
                    .map(|ty| {
                        let TyKind::Universal(var) = *ty.r(s) else {
                            unreachable!()
                        };

                        var
                    }),
                /* in_type */ None,
                /* in_trait */ Some(bound),
            )
            .map(move |_ccx, error| ImportError::HrtbNotCovered {
                binder,
                error: Box::new(error),
            })
            .join(&mut collector);

        // Exit nested universe
        self.opts = old_opts;
        self.hrtb_substs.pop(binders_pushed);

        collector.finish()
    }

    fn import_trait_spec_with_self_ty(
        &mut self,
        wf_self_ty: Option<Ty<'db>>,
        spec: SigTraitSpec<'db>,
    ) -> ImportPromise<'db, TraitSpec<'db>> {
        let s = self.session();

        let span = spec.span.inner();

        let mut collector = MultiPromiseBuilder::new();

        // Let's begin by importing this spec directly.
        let spec_imported = TraitSpec {
            def: spec.def,
            params: spec
                .params
                .r(s)
                .iter()
                .map(|para| match para.kind {
                    SigTraitParamKind::Equals(ty_or_re) => {
                        TraitParam::Equals(self.import_ty_or_re(ty_or_re).flat_join(&mut collector))
                    }
                    SigTraitParamKind::Unspecified(clauses) => TraitParam::Unspecified(
                        self.import_trait_clause_list(clauses)
                            .flat_join(&mut collector),
                    ),
                })
                .intern_iter(s),
        };

        // Now, we can optionally perform WF checks on it.
        let Some(wf_self_ty) = wf_self_ty else {
            return collector.finish().and_value(spec_imported);
        };

        // We instantiate the `spec` as an instance to ensure that each associated type inference
        // variable is bound such that it projects to `applies_to`'s substitution.
        //
        // Consider the following program...
        //
        // ```
        // trait Meow<T: Thump<Self::Other>> {
        //     type Other;
        // }
        //
        // trait Thump<T> {}
        //
        // impl Thump<i32> for u32 {}
        // impl Thump<u32> for u32 {}
        //
        // trait Funny {
        //     type Hehe: Meow<u32>;
        // }
        // ```
        //
        // It should be rejected because an implementation of `Funny` could set `Hehe` to a type
        // that implements `Meow` with an `Other` which is neither `i32` nor `u32`.
        //
        // Meanwhile, a program like this should pass...
        //
        // ```
        // // --- snip ---
        //
        // trait Funny {
        //     type Hehe: Meow<u32> + Meow<u32, Other = u32>;
        // }
        // ```
        //
        // If we didn't bind the inference variable in the first `Meow<u32, Other: <unspec>>` spec,
        // we would fail to prove that `u32: Thump<?infer helper>` with an ambiguity error. However,
        // by binding the projection, we gain knowledge of `Other`'s binding within another clause.
        //
        // Note that obligation alone is not sufficient for well-formedness because the universal
        // type we synthesize for WF-checking the `Funny` trait has the universal specification
        // `Self: Funny<u32, Other: <existential>>`, which would allow this `impl` to trivially pass
        // using inherent type impl rules.
        //
        // We can't make `cause` a delay bug because we could construct edge cases such as...
        //
        // ```
        // // --- snip ---
        //
        // trait Funny {
        //     type Hehe: Meow<u32> + Meow<u32, Other = u32> + Meow<u32, Other = i32>;
        // }
        // ```
        //
        // ...where the last clause fails to pass its self obligation because the earlier clause
        // takes priority.
        let instance = self
            .ccx
            .resolve_trait_spec(self.fuel, &self.opts.universe, wf_self_ty, spec_imported)
            .filter_map(move |_ccx, error| {
                // No filtering needed because we know we're in WF mode.
                Ok(ImportError::NoReflexiveImpl {
                    span,
                    error: Box::new(error),
                })
            })
            .join(&mut collector);

        // Check the parameters.
        let binder = *instance.def.r(s).generics;

        self.ccx
            .ensure_binder_params_wf(
                self.fuel,
                &self.opts.universe,
                binder,
                ClauseImportEnv::new(
                    Some(wf_self_ty),
                    [GenericSubst::new(binder, instance.params)],
                ),
                Some(*instance.def.r(s).regular_generic_count),
                instance.params,
            )
            .map(move |_ccx, error| ImportError::BadTraitSpec {
                spec,
                error: Box::new(error),
            })
            .join(&mut collector);

        collector.finish().and_value(spec_imported)
    }
}

// === HrtbInstantiator === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct InstantiatedTraitSpec<'db> {
    pub spec: TraitSpec<'db>,
    pub params: TyOrReList<'db>,
    pub mapped_binder_defs: HrtbDebruijnDefList<'db>,
}

impl<'db> ClauseCx<'db, '_> {
    pub fn instantiate_hrtb_universal(
        &mut self,
        fuel: ClauseFuel,
        universe: HrtbUniverse,
        value: HrtbBinder<'db>,
    ) -> PromiseValue<'db, InstantiatedTraitSpec<'db>, InstantiateHrtbUniversalError<'db>> {
        let s = self.session();

        let HrtbBinder { defs, inner } = value;

        // Make up new universal variables for our binder.
        let vars = defs
            .r(s)
            .iter()
            .map(|def| match def.kind {
                TyOrReKind::Re => TyOrRe::Re(
                    self.fresh_re_universal(UniversalReVarSourceInfo::InstantiatedHrtbVar),
                ),
                TyOrReKind::Ty => TyOrRe::Ty(self.fresh_ty_universal_root(
                    universe.clone(),
                    UniversalTyRootSourceInfo::InstantiatedHrtb(def.name),
                )),
            })
            .intern_iter::<TyOrReList>(s);

        let mut normalize_errors = MultiPromiseBuilder::new();

        // Initialize their clauses.
        let mut mapped_binder_defs = Vec::new();

        for (&def, &var) in defs.r(s).iter().zip(vars.r(s)) {
            let mapped_clauses =
                HrtbInstantiator::new(self, &mut normalize_errors, universe.clone(), fuel, vars)
                    .fold(def.clauses);

            self.init_any_universal_direct_clauses(var, mapped_clauses);

            mapped_binder_defs.push(HrtbDebruijnDef {
                span: def.span,
                name: def.name,
                kind: def.kind,
                clauses: mapped_clauses,
            })
        }

        let mapped_binder_defs = ListIntern::new_slice(s, &mapped_binder_defs);

        let output =
            HrtbInstantiator::new(self, &mut normalize_errors, universe.clone(), fuel, vars)
                .fold(inner);

        let promise = normalize_errors
            .finish()
            .map(
                move |_ccx, normalize_errors| InstantiateHrtbUniversalError {
                    value,
                    normalize_errors,
                },
            );

        promise.and_value(InstantiatedTraitSpec {
            params: vars,
            spec: output,
            mapped_binder_defs,
        })
    }

    pub fn instantiate_hrtb_infer(
        &mut self,
        fuel: ClauseFuel,
        universe: HrtbUniverse,
        value: HrtbBinder<'db>,
    ) -> PromiseValue<'db, TraitSpec<'db>, InstantiateHrtbInferError<'db>> {
        let s = self.session();

        let HrtbBinder { defs, inner } = value;

        // Make up new inference variables for our binder.
        let vars = defs
            .r(s)
            .iter()
            .map(|def| match def.kind {
                TyOrReKind::Re => TyOrRe::Re(self.fresh_re_infer()),
                TyOrReKind::Ty => TyOrRe::Ty(self.fresh_ty_infer(
                    universe.clone(),
                    InferTyVarSourceInfo::HrtbLhsInstantiation {
                        span: def.span.inner(),
                        clauses: LateInit::uninit(),
                    },
                )),
            })
            .intern_iter::<TyOrReList>(s);

        let mut param_not_valid_collector = MultiPromiseBuilder::new();
        let mut normalize_error_collector = MultiPromiseBuilder::new();

        // Constrain the new inference variables with their obligations.
        for (idx, (&def, &var)) in defs.r(s).iter().zip(vars.r(s)).enumerate() {
            let clauses = HrtbInstantiator::new(
                self,
                &mut normalize_error_collector,
                universe.clone(),
                fuel,
                vars,
            )
            .fold(def.clauses);

            match var {
                TyOrRe::Re(var) => {
                    self.oblige_re_meets_clauses(var, clauses)
                        .map(move |_ccx, error| HrtbInferParamNotValid {
                            idx: idx as u32,
                            kind: HrtbInferParamNotValidKind::RegionNotMet(error),
                        })
                        .join(&mut param_not_valid_collector);
                }
                TyOrRe::Ty(var) => {
                    self.oblige_ty_meets_clauses(fuel, &universe, var, clauses)
                        .map(move |_ccx, error| HrtbInferParamNotValid {
                            idx: idx as u32,
                            kind: HrtbInferParamNotValidKind::TyNotMet(error),
                        })
                        .join(&mut param_not_valid_collector);

                    let TyKind::InferVar(var) = *var.r(s) else {
                        unreachable!()
                    };

                    let InferTyVarSourceInfo::HrtbLhsInstantiation {
                        clauses: clauses_late_init,
                        ..
                    } = self.lookup_infer_ty_src_info(var)
                    else {
                        unreachable!()
                    };

                    LateInit::init(s, &clauses_late_init, clauses);
                }
            }
        }

        // Fold the inner type
        let output = HrtbInstantiator::new(
            self,
            &mut normalize_error_collector,
            universe.clone(),
            fuel,
            vars,
        )
        .fold(inner);

        let promise = typed_joiner! {
            let param_not_valid = param_not_valid_collector.finish();
            let normalize_errors = normalize_error_collector.finish();

            |ccx| InstantiateHrtbInferError {
                value,
                param_not_valid: param_not_valid.unwrap_or_default(),
                normalize_errors: normalize_errors.unwrap_or_default(),
            }
        };

        promise.and_value(output)
    }
}

struct HrtbInstantiator<'db, 'a, 'b> {
    ccx: &'a mut ClauseCx<'db, 'b>,
    normalize_errors: &'a mut MultiPromiseBuilder<'db, TraitSpecResolutionError<'db>>,
    universe: HrtbUniverse,
    fuel: ClauseFuel,
    replace_with: TyOrReList<'db>,
    top: DebruijnTop,
}

impl<'db, 'a, 'b> HrtbInstantiator<'db, 'a, 'b> {
    fn new(
        ccx: &'a mut ClauseCx<'db, 'b>,
        normalize_errors: &'a mut MultiPromiseBuilder<'db, TraitSpecResolutionError<'db>>,
        universe: HrtbUniverse,
        fuel: ClauseFuel,
        replace_with: TyOrReList<'db>,
    ) -> Self {
        let s = ccx.session();

        Self {
            ccx,
            normalize_errors,
            universe,
            fuel,
            replace_with,
            top: DebruijnTop::new(replace_with.r(s).len()),
        }
    }
}

impl<'db> TyFolder<'db> for HrtbInstantiator<'db, '_, '_> {
    type Error = Infallible;

    fn session(&self) -> &'db Session {
        self.ccx.session()
    }

    fn fold_hrtb_binder(
        &mut self,
        binder: HrtbBinder<'db>,
    ) -> Result<HrtbBinder<'db>, Self::Error> {
        let s = self.session();

        let bind_count = binder.defs.r(s).len();

        self.top.move_inwards_by(bind_count);
        let inner = self.super_(binder.inner);
        self.top.move_outwards_by(bind_count);

        Ok(HrtbBinder {
            defs: binder.defs,
            inner,
        })
    }

    fn fold_ty(&mut self, ty: Ty<'db>) -> Result<Ty<'db>, Self::Error> {
        let s = self.session();

        let ty = self.super_(ty);

        match *ty.r(s) {
            TyKind::HrtbVar(var) => {
                let abs = self.top.lookup_relative(var.0).index();

                if abs < self.replace_with.r(s).len() {
                    return Ok(self.replace_with.r(s)[abs].unwrap_ty());
                }
            }
            TyKind::HrtbProjection(HrtbProjection {
                target,
                spec,
                assoc_idx,
            }) if self.top.len() == self.replace_with.r(s).len() => {
                let instance = self
                    .ccx
                    .resolve_trait_spec(self.fuel, &self.universe, target, spec)
                    .filter_map(move |_ccx, error| {
                        // TODO: filter non-fuel errors

                        Ok(error)
                    })
                    .join(self.normalize_errors);

                return Ok(instance.params.r(s)[assoc_idx as usize].unwrap_ty());
            }
            _ => {
                // (fallthrough)
            }
        }

        Ok(self.super_(ty))
    }

    fn fold_re(&mut self, re: Re) -> Result<Re, Self::Error> {
        let s = self.session();

        if let Re::HrtbVar(var) = re {
            let abs = self.top.lookup_relative(var.0).index();

            if abs < self.replace_with.r(s).len() {
                return Ok(self.replace_with.r(s)[abs].unwrap_re());
            }
        }

        Ok(self.super_(re))
    }

    fn fold_universal_proj(
        &mut self,
        _projection: UniversalTyProj<'db>,
    ) -> Result<UniversalTyProj<'db>, Self::Error> {
        // HRTBs only ever contain `HrtbProjection` types which get normalized as needed.
        unreachable!()
    }
}
