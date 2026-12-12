use rustc_errors::{
    TerminalUrl,
    annotate_snippet_emitter_writer::AnnotateSnippetEmitter,
    emitter::{DynEmitter, HumanReadableErrorType, OutputTheme, stderr_destination},
    json::JsonEmitter,
};
use rustc_session::{config, output::ErrorOutputType};
use rustc_span::source_map::SourceMap;
use std::{io, sync::Arc};

// Stolen from `rustc_session`
#[allow(rustc::bad_opt_access)]
pub fn default_emitter(sopts: &config::Options, source_map: Arc<SourceMap>) -> Box<DynEmitter> {
    let macro_backtrace = sopts.unstable_opts.macro_backtrace;
    let track_diagnostics = sopts.unstable_opts.track_diagnostics;
    let terminal_url = match sopts.unstable_opts.terminal_urls {
        TerminalUrl::Auto => {
            match (
                std::env::var("COLORTERM").as_deref(),
                std::env::var("TERM").as_deref(),
            ) {
                (Ok("truecolor"), Ok("xterm-256color"))
                    if sopts.unstable_features.is_nightly_build() =>
                {
                    TerminalUrl::Yes
                }
                _ => TerminalUrl::No,
            }
        }
        t => t,
    };

    let source_map = if sopts.unstable_opts.link_only {
        None
    } else {
        Some(source_map)
    };

    match sopts.error_format {
        ErrorOutputType::HumanReadable { kind, color_config } => match kind {
            HumanReadableErrorType {
                no_graphics,
                short,
                unicode,
            } => {
                let emitter = AnnotateSnippetEmitter::new(stderr_destination(color_config))
                    .sm(source_map)
                    .short_message(short)
                    .diagnostic_width(sopts.diagnostic_width)
                    .macro_backtrace(macro_backtrace)
                    .track_diagnostics(track_diagnostics)
                    .terminal_url(terminal_url)
                    .theme(if unicode {
                        OutputTheme::Unicode
                    } else {
                        OutputTheme::Ascii
                    })
                    .ignored_directories_in_source_blocks(
                        sopts
                            .unstable_opts
                            .ignore_directory_in_diagnostics_source_blocks
                            .clone(),
                    )
                    .no_graphics(no_graphics);
                Box::new(emitter.ui_testing(sopts.unstable_opts.ui_testing))
            }
        },
        ErrorOutputType::Json {
            pretty,
            json_rendered,
            color_config,
        } => Box::new(
            JsonEmitter::new(
                Box::new(io::BufWriter::new(io::stderr())),
                source_map,
                pretty,
                json_rendered,
                color_config,
            )
            .ui_testing(sopts.unstable_opts.ui_testing)
            .ignored_directories_in_source_blocks(
                sopts
                    .unstable_opts
                    .ignore_directory_in_diagnostics_source_blocks
                    .clone(),
            )
            .diagnostic_width(sopts.diagnostic_width)
            .macro_backtrace(macro_backtrace)
            .track_diagnostics(track_diagnostics)
            .terminal_url(terminal_url),
        ),
    }
}
