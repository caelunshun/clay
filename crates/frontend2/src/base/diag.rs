use salsa::SalsaValue;

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
#[non_exhaustive]
pub struct ErrorGuaranteed;

impl ErrorGuaranteed {
    pub fn new_unchecked() -> Self {
        Self
    }
}
