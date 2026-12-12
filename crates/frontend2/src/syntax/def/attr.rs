use crate::{
    base::{Diag, ErrorGuaranteed, LeafDiag, Span, SpanHashable, Symbol},
    symbol,
    syntax::{
        def::{Crate, Item, ModuleItem},
        func::HirExpr,
        types::{AdtItem, TraitItem},
    },
};
use balsa::{LateInit, Obj, Session, obj_pointee};
use salsa::SalsaValue;
use std::fmt;

// === Attributes === //

#[derive(Debug, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct Attribute<'db> {
    pub span: SpanHashable<'db>,
    pub kind: AttributeKind<'db>,
}

obj_pointee!(Attribute<'db>);

#[derive(Debug, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum AttributeKind<'db> {
    Lang(EarlyAttrLang<'db>),
    Late(Obj<'db, HirExpr<'db>>),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub struct EarlyAttrLang<'db> {
    pub name: Symbol<'db>,
}

// === Language Items === //

pub trait LangItemValidator<'db>: Sized {
    type Stored: fmt::Debug + Clone;

    fn as_item(&self, db: &'db Session, stored: Self::Stored) -> Obj<'db, Item<'db>>;

    fn assign(
        &self,
        db: &'db Session,
        item: Obj<'db, Item<'db>>,
        name: Symbol<'db>,
        span: Span<'db>,
    ) -> Result<Self::Stored, ErrorGuaranteed>;
}

#[derive(Debug, Copy, Clone, Default)]
pub struct TraitValidator;

impl<'db> LangItemValidator<'db> for TraitValidator {
    type Stored = Obj<'db, TraitItem<'db>>;

    fn as_item(&self, s: &'db Session, stored: Self::Stored) -> Obj<'db, Item<'db>> {
        stored.r(s).item
    }

    fn assign(
        &self,
        s: &'db Session,
        item: Obj<'db, Item<'db>>,
        name: Symbol<'db>,
        span: Span<'db>,
    ) -> Result<Self::Stored, ErrorGuaranteed> {
        item.r(s).kind.as_trait().ok_or_else(|| {
            Diag::span_err(span, format_args!("`{name}` language item must be a trait")).emit()
        })
    }
}

#[derive(Debug, Copy, Clone, Default)]
pub struct TypeValidator;

impl<'db> LangItemValidator<'db> for TypeValidator {
    type Stored = Obj<'db, AdtItem<'db>>;

    fn as_item(&self, s: &'db Session, stored: Self::Stored) -> Obj<'db, Item<'db>> {
        stored.r(s).item
    }

    fn assign(
        &self,
        s: &'db Session,
        item: Obj<'db, Item<'db>>,
        name: Symbol<'db>,
        span: Span<'db>,
    ) -> Result<Self::Stored, ErrorGuaranteed> {
        item.r(s).kind.as_adt().ok_or_else(|| {
            Diag::span_err(span, format_args!("`{name}` language item must be an ADT")).emit()
        })
    }
}

#[derive(Debug, Copy, Clone, Default)]
pub struct ModuleValidator;

impl<'db> LangItemValidator<'db> for ModuleValidator {
    type Stored = Obj<'db, ModuleItem<'db>>;

    fn as_item(&self, s: &'db Session, stored: Self::Stored) -> Obj<'db, Item<'db>> {
        stored.r(s).item
    }

    fn assign(
        &self,
        s: &'db Session,
        item: Obj<'db, Item<'db>>,
        name: Symbol<'db>,
        span: Span<'db>,
    ) -> Result<Self::Stored, ErrorGuaranteed> {
        item.r(s).kind.as_module().ok_or_else(|| {
            Diag::span_err(
                span,
                format_args!("`{name}` language item must be a module"),
            )
            .emit()
        })
    }
}

macro_rules! define_lang_items {
    ($( $name:ident => $validator:ty $(, $validator_instance:expr)? ;)*) => {
        #[derive(Debug, Clone)]
        pub struct LangItems<'db> {
            $( $name: LateInit<<$validator as LangItemValidator<'db>>::Stored>, )*
        }

        impl Default for LangItems<'_> {
            fn default() -> Self {
                Self { $($name: LateInit::uninit()),* }
            }
        }

        impl<'db> LangItems<'db> {
            pub fn define(
                &self,
                db: &'db Session,
                name: Symbol<'db>,
                name_span: Span<'db>,
                item: Obj<'db, Item<'db>>,
            ) -> Result<(), ErrorGuaranteed> {
                $({
                    thread_local! {
                        static VALIDATOR: $validator = define_lang_items!(
                            @pick_first $({ $validator_instance })? { Default::default() }
                        );
                    }

                    if name == symbol!(db, stringify!($name)) {
                        if let Some(&old) = LateInit::get(&self.$name) {
                            let old = VALIDATOR.with(|validator| validator.as_item(db, old));

                            let mut diag = Diag::span_err(
                                name_span,
                                format_args!(
                                    "language item `{name}` already defined at `{}`",
                                    old.r(db).display_path(db),
                                ),
                            );

                            if let Some(prev_name) = old.r(db).name {
                                diag.push_child(
                                    LeafDiag::span_note(
                                        prev_name.span.inner(),
                                        "previously defined here",
                                    )
                                );
                            }

                            return Err(diag.emit());
                        }

                        let output = VALIDATOR.with(|validator| validator.assign(
                            db,
                            item,
                            name,
                            name_span
                        ))?;

                        LateInit::init(db, &self.$name, output);

                        return Ok(());
                    }
                })*

                Err(
                    Diag::span_err(
                        name_span,
                        format_args!("no such language item with name `{name}`"),
                    )
                    .emit(),
                )
            }

            $(
                pub fn $name(&self) -> Option<<$validator as LangItemValidator<'db>>::Stored> {
                    LateInit::get(&self.$name).cloned()
                }
            )*
        }
    };
    (@pick_first { $($first:tt)* } $({ $($remainder:tt)* })*) => {
        $($first)*
    }
}

impl<'db> LangItems<'db> {
    pub fn populate(&mut self, s: &'db Session, krate: Obj<'db, Crate<'db>>) {
        for &def in &**krate.r(s).items {
            for attr in &**def.r(s).attrs {
                let AttributeKind::Lang(EarlyAttrLang { name }) = attr.r(s).kind else {
                    continue;
                };

                let (Ok(()) | Err(ErrorGuaranteed)) =
                    self.define(s, name, attr.r(s).span.inner(), def);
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
    vec => TypeValidator;
    range => TypeValidator;
    range_from => TypeValidator;
    range_full => TypeValidator;
    range_inclusive => TypeValidator;
    range_to => TypeValidator;
    range_to_inclusive => TypeValidator;
    std_prelude => ModuleValidator;
}
