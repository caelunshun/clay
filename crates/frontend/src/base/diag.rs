use crate::{
    base::{FileId, FileOffset, Span},
    flags::should_print_diagnostic_origins,
    utils::lang::RangeExt as _,
};
use balsa::Session;
use derive_where::derive_where;
use salsa::Accumulator as _;
use std::{
    fmt,
    marker::PhantomData,
    mem, ops,
    panic::Location,
    sync::{Arc, Mutex},
};

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
#[non_exhaustive]
pub struct ErrorGuaranteed;

impl ErrorGuaranteed {
    pub fn new_unchecked() -> Self {
        Self
    }
}

pub trait EmissionGuarantee {
    const REQUIRES_FATAL: bool;

    fn new_result(err: Option<ErrorGuaranteed>) -> Self;
}

impl EmissionGuarantee for Option<ErrorGuaranteed> {
    const REQUIRES_FATAL: bool = false;

    fn new_result(err: Option<ErrorGuaranteed>) -> Self {
        err
    }
}

impl EmissionGuarantee for ErrorGuaranteed {
    const REQUIRES_FATAL: bool = true;

    fn new_result(err: Option<ErrorGuaranteed>) -> Self {
        err.expect("mismatched emission guarantee")
    }
}

// === Context === //

static SESSIONLESS_DIAG_ACCUM_FOR_ICE: Mutex<Vec<DiagAccum>> = Mutex::new(Vec::new());

#[derive(Clone)]
#[salsa::accumulator]
pub struct DiagAccum(Arc<Diag<Option<ErrorGuaranteed>>>);

pub fn flush_diagnostics_in_ice(s: &Session) {
    let diags = mem::take(&mut *SESSIONLESS_DIAG_ACCUM_FOR_ICE.lock().unwrap());
    flush_diagnostics(s, diags.iter());
}

pub fn flush_diagnostics<'d>(
    s: &Session,
    diags: impl IntoIterator<Item = &'d DiagAccum>,
) -> Option<ErrorGuaranteed> {
    SESSIONLESS_DIAG_ACCUM_FOR_ICE.lock().unwrap().clear();

    let mut diags = diags.into_iter().collect::<Vec<_>>();

    diags.sort_by_key(|v| {
        v.0.me
            .primary_span()
            .undurable()
            .as_present()
            .map(|v| v.lo().line_col().line)
    });

    let mut stream = termcolor::StandardStream::stdout(termcolor::ColorChoice::Auto);

    for DiagAccum(diag) in &diags {
        if diag.is_delay_bug() {
            continue;
        }

        emit_pretty(s, &mut stream, &diag);
    }

    let had_fatal = diags
        .iter()
        .find(|DiagAccum(diag)| diag.is_fatal())
        .is_some();

    let had_true_error = diags
        .iter()
        .find(|DiagAccum(diag)| diag.is_fatal() && !diag.is_delay_bug())
        .is_some();

    if had_fatal && !had_true_error {
        println!("Had the following delay bugs with a hard error:");

        for DiagAccum(diag) in &diags {
            if !diag.is_delay_bug() {
                continue;
            }

            emit_pretty(s, &mut stream, &diag);
        }

        panic!("delay bugs encountered without any other hard errors");
    }

    had_fatal.then(ErrorGuaranteed::new_unchecked)
}

// === `Diag` Definition === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum Level {
    Bug,
    Fatal,
    Error,
    DelayBug,
    Warning,
    Note,
    OnceNote,
    Help,
    OnceHelp,
    FailureNote,
}

impl Level {
    pub fn is_fatal(self) -> bool {
        matches!(
            self,
            Level::Bug | Level::DelayBug | Level::Fatal | Level::Error
        )
    }

    pub fn is_delay_bug(self) -> bool {
        matches!(self, Level::DelayBug)
    }
}

pub type SoftDiag = Diag<Option<ErrorGuaranteed>>;
pub type HardDiag = Diag<ErrorGuaranteed>;

#[derive_where(Debug, Clone)]
#[repr(C)]
pub struct Diag<E: EmissionGuarantee> {
    pub _guar: PhantomData<fn(E) -> E>,
    pub me: LeafDiag,
    pub children: Vec<LeafDiag>,
}

impl<E: EmissionGuarantee> Diag<E> {
    pub fn cast_ref<E2: EmissionGuarantee>(&self) -> &Diag<E2> {
        assert!(!E2::REQUIRES_FATAL || self.is_fatal());

        unsafe { &*(self as *const Diag<E> as *const Diag<E2>) }
    }

    pub fn cast_mut<E2: EmissionGuarantee>(&mut self) -> &mut Diag<E2> {
        assert!(!E2::REQUIRES_FATAL || self.is_fatal());

        unsafe { &mut *(self as *mut Diag<E> as *mut Diag<E2>) }
    }

    pub fn cast<E2: EmissionGuarantee>(self) -> Diag<E2> {
        assert!(!E2::REQUIRES_FATAL || self.is_fatal());

        Diag {
            _guar: PhantomData,
            me: self.me,
            children: self.children,
        }
    }

    #[track_caller]
    pub fn emit(mut self) -> E {
        let is_fatal = self.is_fatal();

        if should_print_diagnostic_origins() {
            self.push_child(LeafDiag::new(
                Level::Note,
                format_args!("diagnostic emitted by {}", std::panic::Location::caller()),
            ));
        }

        let diag = DiagAccum(Arc::new(self.cast()));

        Session::with_attached(|s| DiagAccum::accumulate(diag.clone(), s.db()));
        SESSIONLESS_DIAG_ACCUM_FOR_ICE.lock().unwrap().push(diag);

        E::new_result(is_fatal.then(ErrorGuaranteed::new_unchecked))
    }
}

impl HardDiag {
    pub fn span_err(span: Span, message: impl fmt::Display) -> Self {
        LeafDiag::span_err(span, message).promote().cast()
    }

    pub fn anon_err(message: impl fmt::Display) -> Self {
        LeafDiag::new(Level::Error, message).promote().cast()
    }
}

impl SoftDiag {
    pub fn new(level: Level, message: impl fmt::Display) -> Self {
        LeafDiag::new(level, message).promote()
    }

    pub fn span_warn(span: Span, message: impl fmt::Display) -> Self {
        LeafDiag::span_warn(span, message).promote()
    }

    pub fn span_note(span: Span, message: impl fmt::Display) -> Self {
        LeafDiag::span_note(span, message).promote()
    }

    pub fn span_once_note(span: Span, message: impl fmt::Display) -> Self {
        LeafDiag::span_once_note(span, message).promote()
    }
}

impl<E: EmissionGuarantee> Diag<E> {
    pub fn primary(mut self, span: Span, message: impl fmt::Display) -> Self {
        self.push_primary(span, message);
        self
    }

    pub fn secondary(mut self, span: Span, message: impl fmt::Display) -> Self {
        self.push_secondary(span, message);
        self
    }

    pub fn push_primary(&mut self, span: Span, message: impl fmt::Display) -> &mut Self {
        self.me.push_primary(span, message);
        self
    }

    pub fn push_secondary(&mut self, span: Span, message: impl fmt::Display) -> &mut Self {
        self.me.push_secondary(span, message);
        self
    }

    pub fn child(mut self, child: LeafDiag) -> Self {
        self.push_child(child);
        self
    }

    pub fn push_child(&mut self, child: LeafDiag) -> &mut Self {
        self.children.push(child);
        self
    }

    pub fn is_fatal(&self) -> bool {
        self.me.is_fatal() || self.children.iter().any(|v| v.is_fatal())
    }

    pub fn is_delay_bug(&self) -> bool {
        self.me.is_delay_bug() || self.children.iter().any(|v| v.is_delay_bug())
    }

    pub fn to_delay_bug(mut self) -> HardDiag {
        self.me.level = Level::DelayBug;
        self.cast()
    }
}

#[derive(Debug, Clone)]
pub struct LeafDiag {
    pub level: Level,
    pub message: String,
    pub spans: MultiSpan,
}

impl LeafDiag {
    pub fn new(level: Level, message: impl fmt::Display) -> Self {
        Self {
            level,
            message: message.to_string(),
            spans: MultiSpan::default(),
        }
    }

    pub fn primary_span(&self) -> Span {
        self.spans.primary_span()
    }

    pub fn span_err(span: Span, message: impl fmt::Display) -> Self {
        Self::new(Level::Error, message).primary(span, "")
    }

    pub fn span_warn(span: Span, message: impl fmt::Display) -> Self {
        Self::new(Level::Warning, message).primary(span, "")
    }

    pub fn span_note(span: Span, message: impl fmt::Display) -> Self {
        Self::new(Level::Note, message).primary(span, "")
    }

    pub fn span_once_note(span: Span, message: impl fmt::Display) -> Self {
        Self::new(Level::OnceNote, message).primary(span, "")
    }

    pub fn promote(self) -> SoftDiag {
        Diag {
            _guar: PhantomData,
            me: self,
            children: Vec::new(),
        }
    }

    pub fn primary(mut self, span: Span, message: impl fmt::Display) -> Self {
        self.push_primary(span, message);
        self
    }

    pub fn secondary(mut self, span: Span, message: impl fmt::Display) -> Self {
        self.push_secondary(span, message);
        self
    }

    pub fn push_primary(&mut self, span: Span, message: impl fmt::Display) -> &mut Self {
        self.spans.primary.push((span, message.to_string()));

        self
    }

    pub fn push_secondary(&mut self, span: Span, message: impl fmt::Display) -> &mut Self {
        self.spans.secondary.push((span, message.to_string()));

        self
    }

    pub fn is_fatal(&self) -> bool {
        self.level.is_fatal()
    }

    pub fn is_delay_bug(&self) -> bool {
        self.level.is_delay_bug()
    }
}

#[derive(Debug, Clone, Default)]
pub struct MultiSpan {
    pub primary: Vec<(Span, String)>,
    pub secondary: Vec<(Span, String)>,
}

impl MultiSpan {
    pub fn primary_span(&self) -> Span {
        self.primary
            .iter()
            .find(|v| !v.0.is_dummy())
            .map_or(Span::Dummy, |v| v.0)
    }
}

#[track_caller]
pub fn anon_delay_bug(message: impl fmt::Display) -> ErrorGuaranteed {
    Diag::anon_err(format_args!("{}: {message}", Location::caller()))
        .to_delay_bug()
        .emit()
}

// === Emission backends === //

pub fn emit_pretty(s: &Session, writer: &mut dyn termcolor::WriteColor, diag: &SoftDiag) {
    use codespan_reporting::{
        diagnostic::{Diagnostic, Label, LabelStyle, Severity},
        files::{Error as FilesError, Files},
        term::{Config, emit},
    };

    struct FilesAdapter<'a>(&'a Session);

    impl<'a> Files<'a> for FilesAdapter<'a> {
        type FileId = FileId;
        type Name = String;
        type Source = &'a str;

        fn name(&'a self, id: Self::FileId) -> Result<Self::Name, FilesError> {
            Ok(id.path(self.0.db()).display().to_string())
        }

        fn source(&'a self, id: Self::FileId) -> Result<Self::Source, FilesError> {
            Ok(id.text(self.0.db()))
        }

        fn line_index(&'a self, id: Self::FileId, byte_index: usize) -> Result<usize, FilesError> {
            let loc = id
                .segment_info(self.0.db())
                .offset_to_loc(FileOffset::from_usize(byte_index));

            Ok(loc.line as usize)
        }

        fn line_range(
            &'a self,
            id: Self::FileId,
            line_index: usize,
        ) -> Result<ops::Range<usize>, FilesError> {
            Ok(id
                .segment_info(self.0.db())
                .line_span(line_index as u32)
                .map(|v| v.index())
                .to_ops_range())
        }
    }

    fn convert_leaf(diag: &LeafDiag) -> Diagnostic<FileId> {
        Diagnostic::new(match diag.level {
            Level::Bug => Severity::Bug,
            Level::Fatal => Severity::Error,
            Level::Error => Severity::Error,
            Level::DelayBug => Severity::Bug,
            Level::Warning => Severity::Warning,
            Level::Note => Severity::Note,
            Level::OnceNote => Severity::Note,
            Level::Help => Severity::Help,
            Level::OnceHelp => Severity::Help,
            Level::FailureNote => Severity::Help,
        })
        .with_message(&diag.message)
        .with_labels(
            diag.spans
                .primary
                .iter()
                .filter_map(|(sp, msg)| {
                    let sp = sp.undurable().as_present()?;

                    Some(Label {
                        style: LabelStyle::Primary,
                        file_id: sp.file(),
                        range: sp.offset_range().map(|v| v.index()).to_ops_range(),
                        message: msg.clone(),
                    })
                })
                .chain(diag.spans.secondary.iter().filter_map(|(sp, msg)| {
                    let sp = sp.undurable().as_present()?;

                    Some(Label {
                        style: LabelStyle::Secondary,
                        file_id: sp.file(),
                        range: sp.offset_range().map(|v| v.index()).to_ops_range(),
                        message: msg.clone(),
                    })
                }))
                .collect(),
        )
    }

    emit(
        writer,
        &Config::default(),
        &FilesAdapter(s),
        &convert_leaf(&diag.me),
    )
    .unwrap();

    for child in &diag.children {
        emit(
            writer,
            &Config::default(),
            &FilesAdapter(s),
            &convert_leaf(child),
        )
        .unwrap();
    }
}
