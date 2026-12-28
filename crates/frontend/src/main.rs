use balsa::Session;
use clay_frontend::{
    base::{FileId, flush_diagnostics, flush_diagnostics_in_ice},
    hir_builder::{AstModuleNoEqWrapper, resolve_ast_to_crate},
    parse::{ast::parse_file, token::tokenize},
    symbol,
    syntax::defs2::{CrateInfo, CrateIsLocal},
};
use salsa::{Database, DatabaseImpl};
use std::{env, fs, mem::DropGuard, path::Path, thread::panicking};

fn main() {
    color_eyre::install().unwrap();

    let db = DatabaseImpl::new();

    another_entrypoint(&db);
}

#[salsa::tracked(returns(copy))]
fn another_entrypoint(db: &dyn Database) {
    Session::acquire(db, |s| {
        let _ice_diag_guard = DropGuard::new((), |()| {
            if panicking() {
                flush_diagnostics_in_ice(s);
            }
        });

        entrypoint(s.db());
        flush_diagnostics(s, entrypoint::accumulated(s.db()));
    });
}

#[salsa::tracked(returns(copy))]
fn entrypoint(db: &dyn Database) {
    Session::acquire(db, |s| {
        let args = env::args().collect::<Vec<String>>();
        let args = args.iter().map(|v| v.as_str()).collect::<Vec<&str>>();
        let args = &args[..];

        let [_bin_name, std_entrypoint, app_entrypoint] = args else {
            panic!("bad usage");
        };

        // Load all necessary files
        let std_entrypoint = Path::new(std_entrypoint);
        let app_entrypoint = Path::new(app_entrypoint);

        let std_span = FileId::new(
            s.db(),
            std_entrypoint.to_path_buf(),
            String::from_utf8(fs::read(std_entrypoint).unwrap()).unwrap(),
        )
        .full_span(s.db())
        .erase_span();

        let app_span = FileId::new(
            s.db(),
            app_entrypoint.to_path_buf(),
            String::from_utf8(fs::read(app_entrypoint).unwrap()).unwrap(),
        )
        .full_span(s.db())
        .erase_span();

        // Lower `std`
        let std_tokens = tokenize(s, std_span);
        let std_ast = parse_file(&std_tokens);
        let std_crate = resolve_ast_to_crate(
            s.db(),
            CrateInfo {
                import_name: symbol!("std"),
                is_local: CrateIsLocal::No,
            },
            AstModuleNoEqWrapper::new(s.db(), std_ast),
        );

        // Lower `app`
        let app_tokens = tokenize(s, app_span);
        let app_ast = parse_file(&app_tokens);
        let app_crate = resolve_ast_to_crate(
            s.db(),
            CrateInfo {
                import_name: symbol!("app"),
                is_local: CrateIsLocal::Yes,
            },
            AstModuleNoEqWrapper::new(s.db(), app_ast),
        );
    })
}
