use crate::{
    base::Span,
    parse::{
        ast::{AstVisibility, AstVisibilityKind},
        token::Ident,
    },
    semantic::{
        lower::modules::{BuilderItemId, BuilderModuleTree, ItemCategory},
        syntax::{
            Crate, FloatKind, GenericBinder, IntKind, Item, ItemKind, ModuleItem, SigTyKind,
            SimpleTyKind, TypeAliasItem,
        },
    },
    symbol,
};
use balsa::{LateInit, Obj, ObjBuilder, ObjPointee as _};

pub fn synthesize_bootstrap_crate<'db>(hir_builder: &ObjBuilder<'db>) -> Obj<'db, Crate<'db>> {
    let s = hir_builder.session();

    // Prepare crate data
    let name = symbol!(s, "bootstrap");
    let types = [
        (
            symbol!(s, "u8"),
            SigTyKind::Simple(SimpleTyKind::Uint(IntKind::S8)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "u16"),
            SigTyKind::Simple(SimpleTyKind::Uint(IntKind::S16)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "u32"),
            SigTyKind::Simple(SimpleTyKind::Uint(IntKind::S32)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "u64"),
            SigTyKind::Simple(SimpleTyKind::Uint(IntKind::S64)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "i8"),
            SigTyKind::Simple(SimpleTyKind::Int(IntKind::S8)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "i16"),
            SigTyKind::Simple(SimpleTyKind::Int(IntKind::S16)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "i32"),
            SigTyKind::Simple(SimpleTyKind::Int(IntKind::S32)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "i64"),
            SigTyKind::Simple(SimpleTyKind::Int(IntKind::S64)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "f32"),
            SigTyKind::Simple(SimpleTyKind::Float(FloatKind::S32)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "f64"),
            SigTyKind::Simple(SimpleTyKind::Float(FloatKind::S64)).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "bool"),
            SigTyKind::Simple(SimpleTyKind::Bool).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "char"),
            SigTyKind::Simple(SimpleTyKind::Char).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "str"),
            SigTyKind::Simple(SimpleTyKind::Str).wrap(s, Span::dummy(s)),
        ),
        (
            symbol!(s, "Never"),
            SigTyKind::Simple(SimpleTyKind::Never).wrap(s, Span::dummy(s)),
        ),
    ];

    // Build crate
    let mut builder = BuilderModuleTree::new(s.clone());

    let type_alias_items = types
        .iter()
        .map(|&(name, _ty)| {
            builder.push_named_item(
                BuilderItemId::ROOT,
                AstVisibility {
                    span: Span::dummy(s),
                    kind: AstVisibilityKind::Pub,
                },
                ItemCategory::TypeAlias,
                Ident::new(Span::dummy(s), name),
            )
        })
        .collect::<Vec<_>>();

    let krate = Crate {
        name,
        root: LateInit::uninit(),
        prelude: LateInit::uninit(),
        items: LateInit::uninit(),
    }
    .alloc_obj(hir_builder);

    let items = builder.freeze_and_check(hir_builder, krate);

    lower_synthetic_module(hir_builder, items[BuilderItemId::ROOT]);
    lower_synthetic_module(hir_builder, items[BuilderItemId::PRELUDE]);

    for (&item, &(_name, resolves_to)) in type_alias_items.iter().zip(&types) {
        let item = items[item];

        LateInit::init(s, &item.r(s).attrs, Vec::new());

        LateInit::init(
            s,
            &item.r(s).kind,
            ItemKind::TypeAlias(
                TypeAliasItem {
                    item,
                    generics: GenericBinder::default().seal(hir_builder),
                    body: LateInit::new(resolves_to),
                }
                .alloc_obj(hir_builder),
            ),
        );
    }

    krate
}

pub fn lower_synthetic_module<'db>(hir_builder: &ObjBuilder<'db>, item: Obj<'db, Item<'db>>) {
    let s = hir_builder.session();

    LateInit::init(
        s,
        &item.r(s).kind,
        ItemKind::Module(ModuleItem { item }.alloc_obj(hir_builder)),
    );

    LateInit::init(s, &item.r(s).attrs, Vec::new());
}
