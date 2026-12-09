// Why spend 5 minutes to have an LLM do a simple refactor when you could spend 5 hours writing a
// script to perform that same refactor?

#![feature(rustc_private)]
#![feature(exitcode_exit_method)]

use crate::cribbed::default_emitter;
use rustc_data_structures::{fx::FxHashMap, sync::DynSend};
use rustc_driver::Compilation;
use rustc_errors::{Diag, DiagInner, ErrCode, Level, emitter::Emitter};
use rustc_hir::{
    self as hir, GenericArgsParentheses,
    def::DefKind,
    def_id::{DefId, LOCAL_CRATE},
    intravisit::{self as hir_visit, Visitor},
};
use rustc_interface::interface::Compiler;
use rustc_lint::Applicability;
use rustc_middle::ty::{GenericParamDefKind, Ty, TyCtxt, TyKind};
use rustc_session::{EarlyDiagCtxt, output::ErrorOutputType};
use rustc_span::Span;
use rustc_type_ir::{TypeSuperVisitable as _, TypeVisitor};
use std::{collections::hash_map, mem};

extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_hir;
extern crate rustc_hir_id;
extern crate rustc_interface;
extern crate rustc_lint;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_type_ir;

mod cribbed;

const SUGGEST_ERR_CODE: ErrCode = ErrCode::from_u32(6868);

// Adapted from:
// - https://github.com/rust-lang/miri/blob/dcbd2d433597494ae13352e25734c22295a03c27/src/bin/miri.rs#L422
// - https://github.com/rust-lang/miri/blob/dcbd2d433597494ae13352e25734c22295a03c27/src/bin/miri.rs#L375
//
// Our goal is to act exactly like the regular `rustc` binary (so that `cargo` can call us) but add
// additional diagnostics with appropriate suggestions we can auto-apply.
fn main() {
    let early_dcx = EarlyDiagCtxt::new(ErrorOutputType::default());
    let args = rustc_driver::catch_fatal_errors(|| rustc_driver::args::raw_args(&early_dcx))
        .unwrap_or_else(|_| std::process::exit(rustc_driver::EXIT_FAILURE));

    rustc_driver::install_ice_hook("lol no", |_| ());
    rustc_driver::init_rustc_env_logger(&early_dcx);
    rustc_driver::install_ctrlc_handler();

    let exit_code = rustc_driver::catch_with_exit_code(move || {
        rustc_driver::compiler_entrypoint(&args, &mut MyCallbacks {})
    });

    exit_code.exit_process();
}

struct MyCallbacks {}

impl rustc_driver::Callbacks for MyCallbacks {
    // Thank goodness we don't have to override queries.

    fn after_crate_root_parsing(
        &mut self,
        compiler: &Compiler,
        _krate: &mut rustc_ast::Crate,
    ) -> Compilation {
        struct FixFilterEmitter {
            emitter: Box<dyn Emitter + DynSend>,
        }

        impl Emitter for FixFilterEmitter {
            fn emit_diagnostic(&mut self, mut diag: DiagInner) {
                if diag.code != Some(SUGGEST_ERR_CODE) {
                    let mut empty = [];

                    let suggestions = match &mut diag.suggestions {
                        rustc_errors::Suggestions::Enabled(suggestions) => &mut *suggestions,
                        rustc_errors::Suggestions::Sealed(suggestions) => &mut **suggestions,
                        rustc_errors::Suggestions::Disabled => &mut empty,
                    };

                    for suggestion in suggestions {
                        suggestion.applicability = Applicability::Unspecified;
                    }
                }

                self.emitter.emit_diagnostic(diag);
            }

            fn source_map(&self) -> Option<&rustc_span::source_map::SourceMap> {
                self.emitter.source_map()
            }
        }

        compiler.sess.dcx().set_emitter(Box::new(FixFilterEmitter {
            emitter: default_emitter(&compiler.sess.opts, compiler.sess.psess.clone_source_map()),
        }));

        Compilation::Continue
    }

    fn after_expansion<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.crate_name(LOCAL_CRATE).as_str() != "clay_frontend2" {
            return Compilation::Continue;
        }

        let mut patcher = AdtPatcher {
            tcx,
            requires_db: FxHashMap::default(),
            mentions_db_in_ty: false,
        };

        let items = tcx.hir_crate_items(());

        for item_id in items.free_items() {
            let item = tcx.hir_item(item_id);

            if item.is_adt() || matches!(item.kind, hir::ItemKind::TyAlias(..)) {
                patcher.ty_ctor_requires_db_param(item_id.owner_id.to_def_id());
            }

            patcher.visit_item(item);
        }

        Compilation::Continue
    }
}

struct AdtPatcher<'tcx> {
    tcx: TyCtxt<'tcx>,
    requires_db: FxHashMap<DefId, bool>,
    mentions_db_in_ty: bool,
}

impl<'tcx> AdtPatcher<'tcx> {
    pub fn ty_ctor_requires_db_param(&mut self, target: DefId) -> bool {
        let tcx = self.tcx;

        match self.requires_db.entry(target) {
            hash_map::Entry::Occupied(entry) => {
                return *entry.get();
            }
            hash_map::Entry::Vacant(entry) => {
                // Coinductively assumes we don't need the parameter.
                entry.insert(false);
            }
        }

        'prove: {
            if let Some(first_def_param) = tcx.generics_of(target).own_params.first()
                && let GenericParamDefKind::Lifetime = first_def_param.kind
                && first_def_param.name.as_str() == "'db"
            {
                break 'prove;
            }

            struct MentionsDbParamVisitor<'a, 'tcx> {
                patcher: &'a mut AdtPatcher<'tcx>,
                found_db_param: bool,
            }

            impl<'a, 'tcx> TypeVisitor<TyCtxt<'tcx>> for MentionsDbParamVisitor<'a, 'tcx> {
                fn visit_ty(&mut self, t: Ty<'tcx>) {
                    if let TyKind::Adt(def, _) = t.kind() {
                        self.found_db_param |= self.patcher.ty_ctor_requires_db_param(def.did());
                    }

                    t.super_visit_with(self)
                }
            }

            let kind = tcx.def_kind(target);

            if kind.is_adt() {
                for field in tcx.adt_def(target).all_fields() {
                    let mut did_visitor = MentionsDbParamVisitor {
                        patcher: self,
                        found_db_param: false,
                    };
                    did_visitor.visit_ty(tcx.type_of(field.did).skip_binder());

                    if did_visitor.found_db_param {
                        if let Some(target) = target.as_local()
                            && let target = tcx.hir_node_by_def_id(target).expect_item()
                            && let hir::ItemKind::Enum(_, generics, _)
                            | hir::ItemKind::Struct(_, generics, _)
                            | hir::ItemKind::Union(_, generics, _) = target.kind
                        {
                            // Matches rustc behavior (see `point_at_dyn_trait_in_field_def`)
                            if let Some(suggest_span) = generics.span_for_lifetime_suggestion() {
                                suggest_fix(tcx, suggest_span, "'db, ");
                            } else {
                                suggest_fix(tcx, generics.span, "<'db>");
                            }
                        }

                        break 'prove;
                    }
                }
            }

            if kind == DefKind::TyAlias {
                let mut did_visitor = MentionsDbParamVisitor {
                    patcher: self,
                    found_db_param: false,
                };
                did_visitor.visit_ty(tcx.type_of(target).skip_binder());

                if did_visitor.found_db_param {
                    if let Some(target) = target.as_local()
                        && let target = tcx.hir_node_by_def_id(target).expect_item()
                        && let hir::ItemKind::TyAlias(_, generics, _) = target.kind
                    {
                        if let Some(suggest_span) = generics.span_for_lifetime_suggestion() {
                            suggest_fix(tcx, suggest_span, "'db, ");
                        } else {
                            suggest_fix(tcx, generics.span, "<'db>");
                        }
                    }

                    break 'prove;
                }
            }

            return false;
        }

        self.requires_db.insert(target, true);
        true
    }
}

impl<'tcx> hir_visit::Visitor<'tcx> for AdtPatcher<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx hir::Item<'tcx>) {
        let tcx = self.tcx;

        match item.kind {
            hir::ItemKind::Impl(item) => {
                let hir::Impl {
                    generics,
                    of_trait,
                    self_ty,
                    items,
                    constness: _,
                } = item;

                let binds_db_lifetime = generics
                    .params
                    .iter()
                    .any(|param| param.is_lifetime() && param.name.ident().as_str() == "'db");

                self.visit_generics(generics);

                let old_flag = mem::replace(&mut self.mentions_db_in_ty, false);

                if let Some(hir::TraitImplHeader {
                    safety: _,
                    polarity: _,
                    defaultness: _,
                    defaultness_span: _,
                    trait_ref,
                }) = of_trait
                {
                    self.visit_trait_ref(trait_ref);
                }
                self.visit_ty_unambig(self_ty);

                let did_mention_db = self.mentions_db_in_ty;
                self.mentions_db_in_ty = old_flag;

                if did_mention_db && !binds_db_lifetime {
                    if let Some(span) = generics.span_for_lifetime_suggestion() {
                        suggest_fix(tcx, span, "'db, ");
                    } else {
                        suggest_fix(tcx, generics.span.shrink_to_lo(), "<'db>");
                    }
                }

                for item in items {
                    self.visit_impl_item_ref(item);
                }
            }
            _ => {
                hir_visit::walk_item(self, item);
            }
        }
    }

    fn visit_qpath(
        &mut self,
        qpath: &'tcx hir::QPath<'tcx>,
        id: hir::HirId,
        _span: Span,
    ) -> Self::Result {
        match *qpath {
            hir::QPath::Resolved(ref _maybe_qself, ref path) => {
                // Intentionally do not visit self.
                self.visit_path(path, id);
            }
            hir::QPath::TypeRelative(ref qself, ref segment) => {
                // Intentionally do not visit self.
                self.visit_path_segment(segment)
            }
        }
    }

    fn visit_ty(&mut self, ty: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        let tcx = self.tcx;

        // Scan for ADT references which require a `'db` parameter.
        if let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = ty.kind
            && let Some(&hir::PathSegment {
                res:
                    hir::def::Res::Def(
                        hir::def::DefKind::Struct
                        | hir::def::DefKind::Enum
                        | hir::def::DefKind::Union
                        | hir::def::DefKind::TyAlias,
                        target,
                    ),
                args: generics,
                ident,
                ..
            }) = path.segments.last()
            && generics.is_none_or(|v| v.parenthesized == GenericArgsParentheses::No)
            && self.ty_ctor_requires_db_param(target)
        {
            // If we never supply it, make a suggestion!
            let is_missing = 'should_emit: {
                if let Some(generics) = generics {
                    if let Some(arg) = generics.args.first()
                        && let hir::GenericArg::Lifetime(lt) = arg
                    {
                        if tcx.hir_name(lt.hir_id).as_str() == "'db" {
                            self.mentions_db_in_ty = true;
                            break 'should_emit false;
                        }

                        match lt.kind {
                            hir::LifetimeKind::Error(_) => {
                                break 'should_emit true;
                            }
                            _ => {
                                break 'should_emit false;
                            }
                        }
                    }

                    break 'should_emit true;
                } else {
                    break 'should_emit true;
                }
            };

            if is_missing {
                self.mentions_db_in_ty = true;

                if let Some(generics) = generics
                    && let Some(span) = generics.span()
                {
                    suggest_fix(tcx, span.shrink_to_lo(), "'db, ");
                } else {
                    suggest_fix(tcx, ident.span.shrink_to_hi(), "<'db>");
                }

                self.mentions_db_in_ty = true;
            }
        }

        hir_visit::walk_ty(self, ty);
    }
}

fn suggest_fix(tcx: TyCtxt<'_>, span: Span, replacement: &str) {
    if span.from_expansion() {
        return;
    }

    let mut diag = Diag::new(tcx.dcx(), Level::Error, "oh nyo!");
    diag.span(span);
    diag.code(SUGGEST_ERR_CODE);
    diag.span_suggestion(
        span,
        "let's fix this",
        replacement,
        Applicability::MachineApplicable,
    );
    diag.emit();
}
