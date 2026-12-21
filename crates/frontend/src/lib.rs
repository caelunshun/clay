#![expect(clippy::missing_safety_doc)]
#![expect(deprecated)] // TODO: Update `index_vec`
#![expect(future_incompatible)] // `is_xid_continue`

pub mod base;
pub mod flags;
pub mod hir_builder;
pub mod parse;
pub mod semantic;
pub mod syntax;
pub mod utils;
