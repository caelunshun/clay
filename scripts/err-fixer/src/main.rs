#![feature(rustc_private)]
#![feature(exitcode_exit_method)]

use crate::cribbed::default_emitter;
use rustc_ast::Crate;
use rustc_data_structures::sync::DynSend;
use rustc_driver::Compilation;
use rustc_errors::{Diag, DiagInner, ErrCode, Level, Suggestions, emitter::Emitter};
use rustc_hir::{ItemKind, UseKind, UseTree, def::Res, def_id::LOCAL_CRATE};
use rustc_interface::interface::Compiler;
use rustc_lint::Applicability;
use rustc_middle::ty::TyCtxt;
use rustc_session::{EarlyDiagCtxt, output::ErrorOutputType};
use rustc_span::{BytePos, Span, source_map::SourceMap};
use std::{borrow::Cow, mem};

extern crate rustc_ast;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_lint;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

const SUGGEST_ERR_CODE: ErrCode = ErrCode::from_u32(6868);

mod cribbed;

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

    fn after_crate_root_parsing(&mut self, compiler: &Compiler, _krate: &mut Crate) -> Compilation {
        struct FixFilterEmitter {
            emitter: Box<dyn Emitter + DynSend>,
        }

        impl Emitter for FixFilterEmitter {
            fn emit_diagnostic(&mut self, mut diag: DiagInner) {
                let should_include = diag.code == Some(ErrCode::from_u32(433))
                    || diag.code == Some(ErrCode::from_u32(425))
                    || diag.code == Some(SUGGEST_ERR_CODE);

                if !should_include && std::env::var("OMIT_EXCLUDED_DIAGNOSTICS").is_ok() {
                    return;
                }

                let mut suggestions = match mem::take(&mut diag.suggestions) {
                    Suggestions::Enabled(suggestions) => suggestions,
                    Suggestions::Sealed(suggestions) => suggestions.to_vec(),
                    Suggestions::Disabled => Vec::new(),
                };

                suggestions.retain_mut(|suggestion| {
                    suggestion.msg = rustc_errors::DiagMessage::Str(Cow::Owned(
                        "I have been patched!".to_string(),
                    ));

                    suggestion.applicability = if should_include {
                        Applicability::MachineApplicable
                    } else {
                        Applicability::Unspecified
                    };

                    // Custom retain rules
                    if diag.code == Some(ErrCode::from_u32(433))
                        || diag.code == Some(ErrCode::from_u32(425))
                    {
                        suggestion
                            .substitutions
                            .iter()
                            .any(|v| v.parts.iter().any(|v| v.snippet.contains("use")))
                    } else {
                        true
                    }
                });

                diag.suggestions = Suggestions::Enabled(suggestions);

                self.emitter.emit_diagnostic(diag);
            }

            fn source_map(&self) -> Option<&SourceMap> {
                self.emitter.source_map()
            }
        }

        compiler.sess.dcx().set_emitter(Box::new(FixFilterEmitter {
            emitter: default_emitter(&compiler.sess.opts, compiler.sess.psess.clone_source_map()),
        }));

        Compilation::Continue
    }

    fn after_expansion<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.crate_name(LOCAL_CRATE).as_str() != "clay_frontend" {
            return Compilation::Continue;
        }

        let items = tcx.hir_crate_items(());

        for item_id in items.free_items() {
            let item = tcx.hir_item(item_id);
            let ItemKind::Use(use_tree) = &item.kind else {
                continue;
            };

            if let YeetResult::FullyIncorrect = yeet_bad_import(tcx, use_tree) {
                suggest_fix(tcx, item.span, "");
            }
        }

        Compilation::Continue
    }
}

#[derive(Clone)]
enum YeetResult {
    HadCorrectPurgingRemainder,
    FullyIncorrect,
}

// `UseTree` produced by `LoweringContext::lower_use_tree`.
// I assumed the `DefId` for these `Use` items was produced by
// `DefCollector::build_reduced_graph_for_use_tree` but the spans don't seem to match up??
fn yeet_bad_import<'tcx>(tcx: TyCtxt<'tcx>, use_tree: &UseTree<'tcx>) -> YeetResult {
    match use_tree.kind {
        UseKind::Single(_) | UseKind::Glob => {
            if use_tree
                .prefix
                .res
                .present_items()
                .any(|v| !matches!(v, Res::Err))
            {
                YeetResult::HadCorrectPurgingRemainder
            } else {
                YeetResult::FullyIncorrect
            }
        }
        UseKind::Nested { items } => {
            if items.is_empty() {
                // Ensures idempotence.
                return YeetResult::HadCorrectPurgingRemainder;
            }

            let mut any_valid = false;
            let mut to_purge = Vec::new();

            for (tree, _, _) in items {
                match yeet_bad_import(tcx, tree) {
                    YeetResult::HadCorrectPurgingRemainder => {
                        any_valid = true;
                    }
                    YeetResult::FullyIncorrect => {
                        // Just use vibes to find the correct span. Not enough information is
                        // preserved. :(
                        fn full_span<'tcx>(tcx: TyCtxt<'tcx>, tree: &UseTree<'tcx>) -> Span {
                            let sm = tcx.sess.source_map();

                            let span = tree.prefix.span;

                            match tree.kind {
                                // Handles `foo::bar::baz` and `foo::bar::baz as mar`
                                UseKind::Single(ident) => span.to(ident.span),
                                // Handles `foo::bar::*`
                                UseKind::Glob => span.with_hi(span.hi() + BytePos(1)),
                                // Handles `foo::bar::{baz, maz}`
                                UseKind::Nested { items } => {
                                    let mut span = span;

                                    for (item, _, _) in items {
                                        span = span.to(full_span(tcx, item));
                                    }

                                    span = sm.span_extend_to_next_char(span, '}', true);
                                    span.with_hi(span.hi() + BytePos(1))
                                }
                            }
                        }

                        let sm = tcx.sess.source_map();
                        let span = full_span(tcx, tree);
                        let span = sm
                            .span_to_source(span, |text, _lo, hi| {
                                Ok({
                                    if text[hi..].starts_with(",") {
                                        span.with_hi(span.hi() + BytePos(1))
                                    } else {
                                        span
                                    }
                                })
                            })
                            .unwrap_or(span);

                        to_purge.push(span);
                    }
                }
            }

            if any_valid {
                for to_purge in to_purge {
                    suggest_fix(tcx, to_purge, "");
                }

                YeetResult::HadCorrectPurgingRemainder
            } else {
                YeetResult::FullyIncorrect
            }
        }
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
