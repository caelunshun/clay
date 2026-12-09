// Why spend 5 minutes to have an LLM do a simple refactor when you could spend 5 hours writing a
// script to perform that same refactor?

#![feature(rustc_private)]

use rustc_driver::Compilation;
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::interface::Compiler;
use rustc_middle::ty::TyCtxt;
use rustc_session::{EarlyDiagCtxt, output::ErrorOutputType};

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;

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
}

struct MyCallbacks {}

impl rustc_driver::Callbacks for MyCallbacks {
    // Thank goodness we don't have to override queries.

    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.crate_name(LOCAL_CRATE).as_str() != "clay_frontend2" {
            return Compilation::Continue;
        }

        for item_id in tcx.hir_crate_items(()).free_items() {
            let item = tcx.hir_item(item_id);

            if !item.is_adt() {
                continue;
            }

            dbg!(tcx.def_span(item.owner_id.def_id));
        }

        Compilation::Continue
    }
}
