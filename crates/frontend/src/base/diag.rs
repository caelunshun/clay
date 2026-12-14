use crate::{base::Span, flags::should_print_diagnostic_origins};
use balsa::{SalsaValueType as _, Session, salsa_value_type};
use derive_where::derive_where;
use salsa::{Accumulator as _, SalsaValue};
use std::{fmt, marker::PhantomData, panic::Location};

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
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
struct DiagAccum(Diag<'static, Option<ErrorGuaranteed>>);

pub fn flush_diagnostics<'db>(s: &'db Session) {
    todo!();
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

pub type SoftDiag<'db> = Diag<'db, Option<ErrorGuaranteed>>;
pub type HardDiag<'db> = Diag<'db, ErrorGuaranteed>;

#[derive_where(Debug, Clone)]
#[derive(SalsaValue)]
#[repr(C)]
pub struct Diag<'db, E: EmissionGuarantee> {
    pub _guar: PhantomData<fn(E) -> E>,
    pub me: LeafDiag<'db>,
    pub children: Vec<LeafDiag<'db>>,
}

impl<'db, E: EmissionGuarantee> Diag<'db, E> {
    pub fn cast_ref<E2: EmissionGuarantee>(&self) -> &Diag<'db, E2> {
        assert!(!E2::REQUIRES_FATAL || self.is_fatal());

        unsafe { &*(self as *const Diag<'db, E> as *const Diag<'db, E2>) }
    }

    pub fn cast_mut<E2: EmissionGuarantee>(&mut self) -> &mut Diag<'db, E2> {
        assert!(!E2::REQUIRES_FATAL || self.is_fatal());

        unsafe { &mut *(self as *mut Diag<'db, E> as *mut Diag<'db, E2>) }
    }

    pub fn cast<E2: EmissionGuarantee>(self) -> Diag<'db, E2> {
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

        Session::with_attached(|db| {
            DiagAccum::accumulate(
                DiagAccum(unsafe {
                    // TODO: use a no-lifetime implementation; this could eventually become unsound.
                    salsa_value_type!(for<'db> SoftDiag<'db>).upcast_lt(self.cast())
                }),
                db,
            )
        });

        E::new_result(is_fatal.then(ErrorGuaranteed::new_unchecked))
    }
}

impl<'db> HardDiag<'db> {
    pub fn span_err(span: Span<'db>, message: impl fmt::Display) -> Self {
        LeafDiag::span_err(span, message).promote().cast()
    }

    pub fn anon_err(message: impl fmt::Display) -> Self {
        LeafDiag::new(Level::Error, message).promote().cast()
    }
}

impl<'db> SoftDiag<'db> {
    pub fn new(level: Level, message: impl fmt::Display) -> Self {
        LeafDiag::new(level, message).promote()
    }

    pub fn span_warn(span: Span<'db>, message: impl fmt::Display) -> Self {
        LeafDiag::span_warn(span, message).promote()
    }

    pub fn span_note(span: Span<'db>, message: impl fmt::Display) -> Self {
        LeafDiag::span_note(span, message).promote()
    }

    pub fn span_once_note(span: Span<'db>, message: impl fmt::Display) -> Self {
        LeafDiag::span_once_note(span, message).promote()
    }
}

impl<'db, E: EmissionGuarantee> Diag<'db, E> {
    pub fn primary(mut self, span: Span<'db>, message: impl fmt::Display) -> Self {
        self.push_primary(span, message);
        self
    }

    pub fn secondary(mut self, span: Span<'db>, message: impl fmt::Display) -> Self {
        self.push_secondary(span, message);
        self
    }

    pub fn push_primary(&mut self, span: Span<'db>, message: impl fmt::Display) -> &mut Self {
        self.me.push_primary(span, message);
        self
    }

    pub fn push_secondary(&mut self, span: Span<'db>, message: impl fmt::Display) -> &mut Self {
        self.me.push_secondary(span, message);
        self
    }

    pub fn child(mut self, child: LeafDiag<'db>) -> Self {
        self.push_child(child);
        self
    }

    pub fn push_child(&mut self, child: LeafDiag<'db>) -> &mut Self {
        self.children.push(child);
        self
    }

    pub fn is_fatal(&self) -> bool {
        self.me.is_fatal() || self.children.iter().any(|v| v.is_fatal())
    }

    pub fn is_delay_bug(&self) -> bool {
        self.me.is_delay_bug() || self.children.iter().any(|v| v.is_delay_bug())
    }

    pub fn to_delay_bug(mut self) -> HardDiag<'db> {
        self.me.level = Level::DelayBug;
        self.cast()
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct LeafDiag<'db> {
    pub level: Level,
    pub message: String,
    pub spans: MultiSpan<'db>,
}

impl<'db> LeafDiag<'db> {
    pub fn new(level: Level, message: impl fmt::Display) -> Self {
        Self {
            level,
            message: message.to_string(),
            spans: MultiSpan::default(),
        }
    }

    pub fn span_err(span: Span<'db>, message: impl fmt::Display) -> Self {
        Self::new(Level::Error, message).primary(span, "")
    }

    pub fn span_warn(span: Span<'db>, message: impl fmt::Display) -> Self {
        Self::new(Level::Warning, message).primary(span, "")
    }

    pub fn span_note(span: Span<'db>, message: impl fmt::Display) -> Self {
        Self::new(Level::Note, message).primary(span, "")
    }

    pub fn span_once_note(span: Span<'db>, message: impl fmt::Display) -> Self {
        Self::new(Level::OnceNote, message).primary(span, "")
    }

    pub fn promote(self) -> SoftDiag<'db> {
        Diag {
            _guar: PhantomData,
            me: self,
            children: Vec::new(),
        }
    }

    pub fn primary(mut self, span: Span<'db>, message: impl fmt::Display) -> Self {
        self.push_primary(span, message);
        self
    }

    pub fn secondary(mut self, span: Span<'db>, message: impl fmt::Display) -> Self {
        self.push_secondary(span, message);
        self
    }

    pub fn push_primary(&mut self, span: Span<'db>, message: impl fmt::Display) -> &mut Self {
        self.spans.primary.push((span, message.to_string()));

        self
    }

    pub fn push_secondary(&mut self, span: Span<'db>, message: impl fmt::Display) -> &mut Self {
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

#[derive(Debug, Clone, Default, SalsaValue)]
pub struct MultiSpan<'db> {
    pub primary: Vec<(Span<'db>, String)>,
    pub secondary: Vec<(Span<'db>, String)>,
}

#[track_caller]
pub fn anon_delay_bug(message: impl fmt::Display) -> ErrorGuaranteed {
    Diag::anon_err(format_args!("{}: {message}", Location::caller()))
        .to_delay_bug()
        .emit()
}
