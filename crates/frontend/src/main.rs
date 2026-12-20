use balsa::{ObjBuilder, Session};
use clay_frontend::{
    base::{FileId, flush_diagnostics, flush_diagnostics_in_ice},
    parse::{ast::parse_file, token::tokenize},
    semantic::{
        analysis::TyCtxt,
        infer::ImplCache,
        lower::{bootstrap::synthesize_bootstrap_crate, entry::lower_full_ast},
    },
    symbol,
    syntax::defs::LangItems,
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

        // Compile standard library
        let std_tokens = tokenize(s, std_span);
        let std_ast = parse_file(&std_tokens);
        let std_krate = lower_full_ast(s, symbol!("std"), &std_ast, |ctxt| {
            let builder = ObjBuilder::new(s, "bootstrap crate", 0);
            ctxt.push_prelude_glob(*synthesize_bootstrap_crate(&builder).r(s).root);
        });

        let mut impl_cache = ImplCache::default();
        impl_cache.populate(s, std_krate);

        let mut lang_items = LangItems::default();
        lang_items.populate(s, std_krate);

        TyCtxt {
            session: s,
            impl_cache: &impl_cache,
            lang_items: &lang_items,
        }
        .check_crate(std_krate);

        // Compile app
        let app_tokens = tokenize(s, app_span);
        let app_ast = parse_file(&app_tokens);
        let app_krate = lower_full_ast(s, symbol!("app"), &app_ast, |ctxt| {
            ctxt.push_prelude_use(symbol!("std"), *std_krate.r(s).root);
            ctxt.push_prelude_glob(lang_items.std_prelude().unwrap().r(s).item);
        });

        impl_cache.populate(s, app_krate);
        lang_items.populate(s, app_krate);

        TyCtxt {
            session: s,
            impl_cache: &impl_cache,
            lang_items: &lang_items,
        }
        .check_crate(app_krate);
    })
}
