use crate::{
    base::{Diag, ErrorGuaranteed, LeafDiag},
    hir_builder::resolver::PathFmtMode,
    symbol,
    syntax::{
        ast::Ident,
        defs::{
            AdtId, CrateId, DefId, DefIdPathExt, DefIdUpcast, DefIdUpcastTarget, ModuleId, TraitId,
        },
    },
};
use balsa::Session;
use salsa::Database;
use std::fmt;

// === Query === //

#[salsa::tracked]
pub fn krate_lang_items(db: &dyn Database, krate: CrateId) -> LangItems {
    Session::acquire(db, |s| todo!())
}

// === Validator === //

pub trait LangItemValidator: Sized {
    type Stored: fmt::Debug + Clone + DefIdUpcast<DefId>;

    fn assign(
        &self,
        s: &Session,
        attr: Ident,
        item: DefId,
    ) -> Result<Self::Stored, ErrorGuaranteed>;
}

#[derive(Debug, Copy, Clone, Default)]
pub struct TraitValidator;

impl LangItemValidator for TraitValidator {
    type Stored = TraitId;

    fn assign(
        &self,
        s: &Session,
        attr: Ident,
        item: DefId,
    ) -> Result<Self::Stored, ErrorGuaranteed> {
        item.as_trait(s).map_err(|_| {
            Diag::span_err(
                attr.span,
                format_args!("`{}` language item must be a trait", attr.text),
            )
            .emit()
        })
    }
}

#[derive(Debug, Copy, Clone, Default)]
pub struct AdtValidator;

impl LangItemValidator for AdtValidator {
    type Stored = AdtId;

    fn assign(
        &self,
        s: &Session,
        attr: Ident,
        item: DefId,
    ) -> Result<Self::Stored, ErrorGuaranteed> {
        item.as_adt(s).map_err(|_| {
            Diag::span_err(
                attr.span,
                format_args!("`{}` language item must be an ADT", attr.text),
            )
            .emit()
        })
    }
}

#[derive(Debug, Copy, Clone, Default)]
pub struct ModuleValidator;

impl LangItemValidator for ModuleValidator {
    type Stored = ModuleId;

    fn assign(
        &self,
        s: &Session,
        attr: Ident,
        item: DefId,
    ) -> Result<Self::Stored, ErrorGuaranteed> {
        item.as_module(s).map_err(|_| {
            Diag::span_err(
                attr.span,
                format_args!("`{}` language item must be a module", attr.text),
            )
            .emit()
        })
    }
}

// === Lang Items === //

macro_rules! define_lang_items {
    ($( $name:ident => $validator:ty $(, $validator_instance:expr)? ;)*) => {
        #[derive(Debug, Clone, Hash, Eq, PartialEq, Default)]
        pub struct LangItems {
            $( $name: Option<<$validator as LangItemValidator>::Stored>, )*
        }

        impl LangItems {
            pub fn define(
                &mut self,
                s: &Session,
                attr: Ident,
                item: DefId,
            ) -> Result<(), ErrorGuaranteed> {
                $({
                    thread_local! {
                        static VALIDATOR: $validator = define_lang_items!(
                            @pick_first $({ $validator_instance })? { Default::default() }
                        );
                    }

                    if attr.text == symbol!(stringify!($name)) {
                        if let Some(old) = &self.$name {
                            let old = old.upcast::<DefId>();

                            let mut diag = Diag::span_err(
                                attr.span,
                                format_args!(
                                    "language item `{}` already defined at `{}`",
                                    attr.text,
                                    old.path(s, PathFmtMode::CANONICAL_FOR_DIAG.to_opts(None)),
                                ),
                            );

                            diag.push_child(
                                LeafDiag::span_note(
                                    **old.span(s.db()),
                                    "previously defined here",
                                )
                            );

                            return Err(diag.emit());
                        }

                        let output = VALIDATOR.with(|validator| validator.assign(
                            s,
                            attr,
                            item,
                        ))?;

                        self.$name = Some(output);

                        return Ok(());
                    }
                })*

                Err(
                    Diag::span_err(
                        attr.span,
                        format_args!("no such language item with name `{}`", attr.text),
                    )
                    .emit(),
                )
            }

            $(
                pub fn $name(&self) -> Option<<$validator as LangItemValidator>::Stored> {
                    self.$name.clone()
                }
            )*
        }
    };
    (@pick_first { $($first:tt)* } $({ $($remainder:tt)* })*) => {
        $($first)*
    }
}

impl LangItems {
    pub fn populate(&mut self, s: &Session, krate: CrateId) {
        for &def in &**krate.r(s).items {
            for attr in &**def.r(s).attrs {
                let AttributeKind::Lang(EarlyAttrLang { name }) = attr.r(s).kind else {
                    continue;
                };

                let (Ok(()) | Err(ErrorGuaranteed)) = self.define(s, name, attr.r(s).span, def);
            }
        }
    }
}

define_lang_items! {
    deref_mut_trait => TraitValidator;
    deref_trait => TraitValidator;
    fn_mut_trait => TraitValidator;
    fn_once_trait => TraitValidator;
    fn_trait => TraitValidator;
    index_trait => TraitValidator;
    iterator_trait => TraitValidator;
    into_iterator_trait => TraitValidator;
    add_trait => TraitValidator;
    sub_trait => TraitValidator;
    mul_trait => TraitValidator;
    div_trait => TraitValidator;
    rem_trait => TraitValidator;
    bit_xor_trait => TraitValidator;
    bit_and_trait => TraitValidator;
    bit_or_trait => TraitValidator;
    bit_shl_trait => TraitValidator;
    bit_shr_trait => TraitValidator;
    partial_eq_trait => TraitValidator;
    ord_trait => TraitValidator;
    not_trait => TraitValidator;
    neg_trait => TraitValidator;
    add_assign_trait => TraitValidator;
    sub_assign_trait => TraitValidator;
    mul_assign_trait => TraitValidator;
    div_assign_trait => TraitValidator;
    rem_assign_trait => TraitValidator;
    bit_xor_assign_trait => TraitValidator;
    bit_and_assign_trait => TraitValidator;
    bit_or_assign_trait => TraitValidator;
    bit_shl_assign_trait => TraitValidator;
    bit_shr_assign_trait => TraitValidator;
    vec => AdtValidator;
    range => AdtValidator;
    range_from => AdtValidator;
    range_full => AdtValidator;
    range_inclusive => AdtValidator;
    range_to => AdtValidator;
    range_to_inclusive => AdtValidator;
    std_prelude => ModuleValidator;
}
