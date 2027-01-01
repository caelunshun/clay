use crate::{
    base::Symbol,
    hir_builder::resolver::{PathFmtMode, PathFmtOpts},
    semantic::infer::ClauseCx,
    syntax::{
        defs::{AdtCtor, DefId, DefIdPathExt, DefIdWrapper, GenericOwnerExt},
        types::{
            AdtInstance, DebruijnMap, FloatKind, FnInstance, FnOwner, HrtbBinder, HrtbDebruijn,
            HrtbDebruijnDef, HrtbProjection, InferReVar, InferTyVar, InferTyVarSourceInfo, IntKind,
            Re, SimpleTyKind, SimpleTySet, TraitClause, TraitClauseList, TraitParam, TraitSpec, Ty,
            TyKind, TyOrRe, TyOrReList, UniversalReVar, UniversalReVarSourceInfo, UniversalTy,
            UniversalTyProj, UniversalTyProjInner, UniversalTyRoot, UniversalTyRootSourceInfo,
        },
    },
    utils::{
        format::{SimpleListFormatGlue, format_list, format_list_into},
        salsa::{ListIntern as _, ValueIntern as _},
    },
};
use balsa::{Obj, Session};
use std::{
    cell::RefCell,
    fmt::{self, Display as _, Write},
};

// === PrettyFmtCx === //

impl<'sess> ClauseCx<'sess> {
    pub fn pretty(&self, opts: ClausePrettyFmtOpts) -> ClausePrettyFmtCx<'_, 'sess> {
        ClausePrettyFmtCx::new(self, opts)
    }
}

pub struct ClausePrettyFmtCx<'a, 'sess> {
    ccx: &'a ClauseCx<'sess>,
    opts: ClausePrettyFmtOpts,
    fmt_state: RefCell<FmtState>,
}

#[derive(Debug, Clone, Default)]
pub struct ClausePrettyFmtOpts {
    pub verbose: bool,
}

#[derive(Default)]
struct FmtState {
    hrtb_defs: DebruijnMap<Symbol>,
}

impl<'a, 'sess> ClausePrettyFmtCx<'a, 'sess> {
    pub fn new(ccx: &'a ClauseCx<'sess>, opts: ClausePrettyFmtOpts) -> Self {
        Self {
            ccx,
            opts,
            fmt_state: RefCell::default(),
        }
    }

    pub fn ccx(&self) -> &'a ClauseCx<'sess> {
        self.ccx
    }

    pub fn session(&self) -> &'sess Session {
        self.ccx.session()
    }

    pub fn path_fmt_opts(&self) -> PathFmtOpts<DefId> {
        PathFmtMode::PUBLIC_FOR_DIAG.to_opts(Some(self.ccx.scope()))
    }

    pub fn ty_or_re(&self, value: TyOrRe) -> impl fmt::Display {
        fmt::from_fn(move |f| match value {
            TyOrRe::Re(re) => self.re(re).fmt(f),
            TyOrRe::Ty(ty) => self.ty(ty).fmt(f),
        })
    }

    pub fn re(&self, value: Re) -> impl fmt::Display {
        fmt::from_fn(move |f| match value {
            Re::Gc => f.write_str("'gc"),
            Re::HrtbVar(debruijn) => write!(f, "'{}", self.hrtb_debruijn(debruijn)),
            Re::InferVar(infer) => {
                if infer != InferReVar::ERASED {
                    write!(f, "'?{}", infer.index())
                } else {
                    write!(f, "'erased")
                }
            }
            Re::UniversalVar(re) => self.universal_re(re).fmt(f),
            Re::Error(_) => f.write_str("'error"),
        })
    }

    pub fn universal_re(&self, value: UniversalReVar) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            match self.ccx().lookup_universal_re_src_info(value) {
                UniversalReVarSourceInfo::Root(re) => {
                    write!(f, "'{}", re.r(s).lifetime.name)
                }
                UniversalReVarSourceInfo::UniversalTyRepr(universal) => {
                    if self.opts.verbose {
                        write!(f, "'universal({})", self.universal_ty(universal))
                    } else {
                        self.universal_ty(universal).fmt(f)
                    }
                }
                UniversalReVarSourceInfo::UnitTest(name) => f.write_str(name),
                // TODO
                UniversalReVarSourceInfo::InstantiatedHrtbVar
                | UniversalReVarSourceInfo::HrtbWf { .. }
                | UniversalReVarSourceInfo::MirPlace(..) => {
                    write!(f, "'u{}", value.index())
                }
            }
        })
    }

    pub fn ty(&self, value: Ty) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            match *value.r(s) {
                TyKind::Simple(kind) => self.simple_ty_kind(kind).fmt(f),
                TyKind::Reference(lt, muta, pointee) => {
                    write!(
                        f,
                        "&{} {}{}",
                        self.re(lt),
                        muta.opt_qual_space(),
                        self.ty(pointee)
                    )
                }
                TyKind::Adt(instance) => self.adt_instance(instance).fmt(f),
                TyKind::Trait(lt, muta, clauses) => {
                    write!(
                        f,
                        "&{} {}dyn {}",
                        self.re(lt),
                        muta.opt_qual_space(),
                        self.trait_clause_list(clauses)
                    )
                }
                TyKind::Tuple(types) => {
                    if let [unique] = types.r(s) {
                        write!(f, "({},)", self.ty(*unique))
                    } else {
                        write!(
                            f,
                            "({})",
                            format_list(
                                types.r(s).iter().map(|value| self.ty(*value)),
                                SimpleListFormatGlue::COMMA_LIST,
                            ),
                        )
                    }
                }
                TyKind::FnDef(def) => self.fn_instance(def).fmt(f),
                TyKind::HrtbVar(var) => self.hrtb_debruijn(var).fmt(f),
                TyKind::HrtbProjection(HrtbProjection {
                    target,
                    as_spec: spec,
                    assoc_idx,
                }) => {
                    write!(
                        f,
                        "<{} as {}>::{}",
                        self.ty(target),
                        self.trait_spec(spec),
                        spec.def.generics(s).r(s).defs[assoc_idx as usize]
                            .ident(s)
                            .text(),
                    )
                }
                TyKind::InferVar(var) => self.infer_ty_var(var).fmt(f),
                TyKind::Universal(var) => self.universal_ty(var).fmt(f),
                TyKind::Error(_) => f.write_str("<error>"),
            }
        })
    }

    pub fn simple_ty_kind(&self, value: SimpleTyKind) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            f.write_str(match value {
                SimpleTyKind::Never => "Never",
                SimpleTyKind::Bool => "bool",
                SimpleTyKind::Char => "char",
                SimpleTyKind::Int(IntKind::S8) => "i8",
                SimpleTyKind::Int(IntKind::S16) => "i16",
                SimpleTyKind::Int(IntKind::S32) => "i32",
                SimpleTyKind::Int(IntKind::S64) => "i64",
                SimpleTyKind::Uint(IntKind::S8) => "u8",
                SimpleTyKind::Uint(IntKind::S16) => "u16",
                SimpleTyKind::Uint(IntKind::S32) => "u32",
                SimpleTyKind::Uint(IntKind::S64) => "u64",
                SimpleTyKind::Float(FloatKind::S32) => "f32",
                SimpleTyKind::Float(FloatKind::S64) => "f64",
                SimpleTyKind::Str => "str",
            })
        })
    }

    pub fn adt_instance(&self, value: AdtInstance) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let AdtInstance { def, params } = value;
            self.simple_ctor(def.as_def_id(), params).fmt(f)
        })
    }

    pub fn trait_clause_list(&self, value: TraitClauseList) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            format_list_into(
                f,
                value.r(s).iter().map(|&clause| self.trait_clause(clause)),
                SimpleListFormatGlue::PLUS_LIST,
            )
        })
    }

    pub fn trait_clause(&self, value: TraitClause) -> impl fmt::Display {
        fmt::from_fn(move |f| match value {
            TraitClause::Outlives(dir, other) => {
                write!(f, "{} {}", dir.kw(), self.ty_or_re(other))
            }
            TraitClause::Trait(binder) => self.hrtb_binder(binder).fmt(f),
        })
    }

    pub fn hrtb_binder(&self, value: HrtbBinder) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            let HrtbBinder { defs, inner } = value;

            if !defs.r(s).is_empty() {
                f.write_str("for<")?;
                format_list_into(
                    f,
                    defs.r(s).iter().map(|&def| self.hrtb_debruijn_def(def)),
                    SimpleListFormatGlue::COMMA_LIST,
                )?;
                f.write_str("> ")?;
            }

            let count = self
                .fmt_state
                .borrow_mut()
                .hrtb_defs
                .push(defs.r(s).iter().map(|v| v.name));

            self.trait_spec(inner).fmt(f)?;
            self.fmt_state.borrow_mut().hrtb_defs.pop(count);

            Ok(())
        })
    }

    pub fn hrtb_debruijn_def(&self, value: HrtbDebruijnDef) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            let HrtbDebruijnDef {
                span: _,
                name,
                kind: _,
                clauses,
            } = value;

            f.write_str(name.text(s.db()))?;

            if clauses.r(s).is_empty() {
                return Ok(());
            }

            write!(f, ": {}", self.trait_clause_list(clauses))?;
            Ok(())
        })
    }

    pub fn hrtb_debruijn(&self, value: HrtbDebruijn) -> impl fmt::Display {
        fmt::from_fn(
            move |f| match self.fmt_state.borrow().hrtb_defs.try_lookup(value.0) {
                Some(name) => name.fmt(f),
                None => write!(f, "debruijn({})", value.0.idx()),
            },
        )
    }

    pub fn trait_spec(&self, value: TraitSpec) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            let TraitSpec { def, params } = value;
            self.item(def.as_def_id()).fmt(f)?;
            let generics = format_list(
                params
                    .r(s)
                    .iter()
                    .enumerate()
                    .filter_map(|(def_idx, para)| {
                        if def_idx < def.regular_generic_count(s) {
                            let TraitParam::Equals(para) = *para else {
                                unreachable!()
                            };
                            return Some(self.ty_or_re(para).to_string());
                        }
                        let name = def.generics(s).r(s).defs[def_idx].ident(s).text();
                        match *para {
                            TraitParam::Equals(para) => {
                                Some(format!("{name} = {}", self.ty_or_re(para)))
                            }
                            TraitParam::Unspecified(clauses) => {
                                if !clauses.r(s).is_empty() {
                                    Some(format!("{name}: {}", self.trait_clause_list(clauses)))
                                } else {
                                    None
                                }
                            }
                        }
                    }),
                SimpleListFormatGlue::COMMA_LIST,
            );
            if !generics.is_empty() {
                write!(f, "<{generics}>")?;
            }
            Ok(())
        })
    }

    pub fn item(&self, value: DefId) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            value.path_into(f, s, self.path_fmt_opts())
        })
    }

    pub fn adt_ctor(&self, value: Obj<AdtCtor>) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            f.write_str(
                &value
                    .r(s)
                    .owner
                    .bare_identified_what(s, self.path_fmt_opts()),
            )
        })
    }

    pub fn infer_ty_var(&self, value: InferTyVar) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            match self.ccx().lookup_ty_infer_var_without_poll(value) {
                Ok(resolved) => self.ty(resolved).fmt(f),
                Err(root) => {
                    if self.opts.verbose {
                        write!(f, "?({:?}) ", root.root)?;
                    }
                    match self.ccx().lookup_infer_ty_src_info(root.root) {
                        InferTyVarSourceInfo::Projection { self_ty, spec, idx } => {
                            write!(
                                f,
                                "<{} as {}>::{}",
                                self.ty(self_ty),
                                self.trait_spec(spec),
                                spec.def.generics(s).r(s).defs[idx as usize].ident(s).text(),
                            )?;
                        }
                        InferTyVarSourceInfo::LateAssocElabPlaceholder
                        | InferTyVarSourceInfo::HrtbLhsInstantiation { .. }
                        | InferTyVarSourceInfo::DirectlyImported { .. }
                        | InferTyVarSourceInfo::TraitParam { .. }
                        | InferTyVarSourceInfo::ImplBlockParam { .. }
                        | InferTyVarSourceInfo::LateBoundFnGeneric { .. }
                        | InferTyVarSourceInfo::Local { .. }
                        | InferTyVarSourceInfo::FunctionArgs { .. }
                        | InferTyVarSourceInfo::FunctionRetVal { .. }
                        | InferTyVarSourceInfo::MethodReceiver { .. }
                        | InferTyVarSourceInfo::OverloadedResult { .. }
                        | InferTyVarSourceInfo::Literal { .. }
                        | InferTyVarSourceInfo::ForLoopElem { .. }
                        | InferTyVarSourceInfo::IndexInput { .. }
                        | InferTyVarSourceInfo::IndexOutput { .. }
                        | InferTyVarSourceInfo::LoopDemand { .. }
                        | InferTyVarSourceInfo::HoleInfer { .. }
                        | InferTyVarSourceInfo::PatType { .. }
                        | InferTyVarSourceInfo::EmptyArrayElem { .. }
                        | InferTyVarSourceInfo::UnifyHelper
                        | InferTyVarSourceInfo::DerefHelper
                        | InferTyVarSourceInfo::MethodLookupHelper => {
                            write!(f, "_")?;
                        }
                    }
                    Ok(())
                }
            }
        })
    }

    pub fn simple_ty_set(&self, value: SimpleTySet) -> impl fmt::Display {
        fmt::from_fn(move |f| format_list_into(f, value.names(), SimpleListFormatGlue::PIPE_LIST))
    }

    pub fn universal_ty(&self, value: UniversalTy) -> impl fmt::Display {
        fmt::from_fn(move |f| match value {
            UniversalTy::Root(var) => self.universal_ty_root(var).fmt(f),
            UniversalTy::Projection(projection) => self.univeral_ty_proj(projection).fmt(f),
        })
    }

    pub fn universal_ty_root(&self, value: UniversalTyRoot) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            if self.opts.verbose {
                write!(f, "u({}) ", value.index())?;
            }
            match self.ccx().lookup_universal_ty_root_src_info(value) {
                UniversalTyRootSourceInfo::Root(generic) => {
                    write!(f, "{}", generic.r(s).ident.text)
                }
                UniversalTyRootSourceInfo::UsedDyn { span, site } => write!(
                    f,
                    "existential #{site:?} (dyn {clauses} from {span})",
                    clauses = self.trait_clause_list(
                        self.ccx().direct_ty_universal_clauses_possibly_floating(
                            UniversalTy::Root(value)
                        ),
                    ),
                    span = span.undurable(),
                ),
                UniversalTyRootSourceInfo::InstantiatedHrtb(name) => write!(f, "{name}"),
                UniversalTyRootSourceInfo::WfTraitSelf => write!(f, "Self"),
                UniversalTyRootSourceInfo::WfReflexive { clauses: _ } => {
                    write!(f, "[clause WF helper]")
                }
                UniversalTyRootSourceInfo::WfHrtbUniversal { binder, idx } => {
                    write!(f, "{}", binder.defs.r(s)[idx as usize].name)
                }
            }
        })
    }

    pub fn univeral_ty_proj(&self, value: UniversalTyProj) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            let UniversalTyProjInner {
                target,
                as_spec,
                assoc_idx,
                cache_idx,
            } = *value.r(s);
            if self.opts.verbose {
                write!(f, "u({cache_idx:?}) ")?;
            }
            write!(
                f,
                "<{} as {}>::{}",
                self.universal_ty(target),
                self.trait_spec(as_spec),
                as_spec.def.generics(s).r(s).defs[assoc_idx as usize]
                    .ident(s)
                    .text(),
            )
        })
    }

    pub fn fn_instance(&self, value: FnInstance) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            f.write_str("fn @ ")?;
            match value.r(s).owner {
                FnOwner::Item(def) => {
                    write!(f, "{}", self.item(def.as_def_id()))?;
                }
                FnOwner::Trait {
                    instance,
                    self_ty,
                    method,
                } => {
                    write!(
                        f,
                        "<{} as {}>::{}",
                        self.ty(self_ty),
                        self.trait_spec(instance),
                        method.name(s).text,
                    )?;
                }
                FnOwner::Inherent { self_ty, method } => {
                    write!(f, "<{}>::{}", self.ty(self_ty), method.name(s).text)?;
                }
                FnOwner::AdtCtor(ctor) => {
                    ctor.r(s).owner.path(s, self.path_fmt_opts()).fmt(f)?;
                }
            }
            if let Some(early) = value.r(s).early_args
                && !early.r(s).is_empty()
            {
                f.write_char('<')?;
                format_list_into(
                    f,
                    early.r(s).iter().map(|&def| self.ty_or_re(def)),
                    SimpleListFormatGlue::COMMA_LIST,
                )?;
                f.write_char('>')?;
            }
            Ok(())
        })
    }

    fn simple_ctor(&self, def: DefId, args: TyOrReList) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            if args.r(s).is_empty() {
                self.item(def).fmt(f)
            } else {
                write!(
                    f,
                    "{}<{}>",
                    self.item(def),
                    format_list(
                        args.r(s).iter().map(|&value| self.ty_or_re(value)),
                        SimpleListFormatGlue::COMMA_LIST,
                    ),
                )
            }
        })
    }
}
