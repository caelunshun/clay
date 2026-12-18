use crate::{base::Span, flags::should_print_diagnostic_origins};
use balsa::Session;
use derive_where::derive_where;
use salsa::Accumulator as _;
use std::{fmt, marker::PhantomData, panic::Location};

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

#[salsa::accumulator]
pub struct DiagAccum(Diag<Option<ErrorGuaranteed>>);

pub fn flush_diagnostics(s: &Session, mut diags: Vec<&DiagAccum>) {
    diags.sort_by_key(|v| {
        v.0.me
            .spans
            .primary
            .first()
            .and_then(|v| v.0.undurable().as_present())
            .map(|v| v.lo().line_col())
    });

    for diag in diags {
        dbg!(&diag.0);
    }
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

        Session::with_attached(|s| DiagAccum::accumulate(DiagAccum(self.cast()), s.db()));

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

#[track_caller]
pub fn anon_delay_bug(message: impl fmt::Display) -> ErrorGuaranteed {
    Diag::anon_err(format_args!("{}: {message}", Location::caller()))
        .to_delay_bug()
        .emit()
}
