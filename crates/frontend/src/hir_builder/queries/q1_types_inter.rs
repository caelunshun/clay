use crate::{
    base::{Diag, LeafDiag},
    hir_builder::queries::q0_def_resolve::{ast_for_struct, ast_for_trait},
    syntax::{
        ast::{AstGenericDef, AstGenericParamList},
        defs2::GenericOwnerId,
        types::{
            AnyGeneric, AnyGenericIdent, GenericBinder, GenericClauseHolder, RegionGeneric,
            SigTraitClauseList, TypeGeneric, resolve_generic_clause_holder,
        },
    },
};
use balsa::{LateInit, Obj, ObjBuilder, ObjPointee as _, Session, specify_query, split_query};
use clay_core::FastHashMap;
use salsa::Database;

specify_query! {
    fn generic_binder_resolve_ast(GenericClauseHolder) -> Option<u32> {
        None
    }
}

split_query! {
    impl resolve_generic_clause_holder = fn(
        db: &dyn Database,
        id: GenericClauseHolder,
    ) -> SigTraitClauseList
    where (generic_binder_resolve_ast(*db, *id).is_some())
    {
        Session::acquire(db, |s| {
            todo!()
        })
    }
}

#[salsa::tracked(returns(copy))]
pub fn generic_binder(db: &dyn Database, def: GenericOwnerId) -> Obj<GenericBinder> {
    Session::acquire(db, |s| {
        let builder = ObjBuilder::new(s, "generics", 0);

        match def {
            GenericOwnerId::Trait(id) => {
                let ast = ast_for_trait(s.db(), id);

                todo!()
            }
            GenericOwnerId::Struct(id) => {
                let mut binder = GenericBinder::default();
                let ast = ast_for_struct(s.db(), id);

                if let Some(generics) = &ast.generics {
                    lower_generic_defs(&builder, &mut binder, generics);
                }

                check_generic_defs_for_duplicates(binder.defs.iter().map(|v| v.ident(s)));

                binder.seal(&builder)
            }
            GenericOwnerId::Enum(enum_id) => todo!(),
            GenericOwnerId::Fn(fn_id) => todo!(),
            GenericOwnerId::TypeAlias(type_alias_id) => todo!(),
        }
    })
}

fn lower_generic_defs<'ast>(
    builder: &ObjBuilder<'_>,
    binder: &mut GenericBinder,
    ast: &'ast AstGenericParamList,
) {
    let s = builder.session();

    for def in &ast.list {
        let Some(def_kind) = def.kind.as_generic_def() else {
            Diag::span_err(def.span, "expected generic parameter definition").emit();
            continue;
        };

        match def_kind {
            AstGenericDef::Re(lifetime, clauses) => {
                binder.defs.push(AnyGeneric::Re(
                    RegionGeneric {
                        span: def.span,
                        lifetime,
                        binder: LateInit::uninit(),
                        clauses: {
                            let holder = GenericClauseHolder::new(s.db());
                            // TODO
                            generic_binder_resolve_ast::specify(s.db(), holder, Some(0));
                            holder
                        },
                    }
                    .alloc_obj(builder),
                ));
            }
            AstGenericDef::Ty(ident, clauses) => {
                binder.defs.push(AnyGeneric::Ty(
                    TypeGeneric {
                        span: def.span,
                        ident,
                        binder: LateInit::uninit(),
                        clauses: {
                            let holder = GenericClauseHolder::new(s.db());
                            // TODO
                            generic_binder_resolve_ast::specify(s.db(), holder, Some(0));
                            holder
                        },
                    }
                    .alloc_obj(builder),
                ));
            }
        }
    }
}

fn check_generic_defs_for_duplicates(defs: impl IntoIterator<Item = AnyGenericIdent>) {
    let mut bound_re_names = FastHashMap::default();
    let mut bound_ty_names = FastHashMap::default();

    for def in defs {
        match def {
            AnyGenericIdent::Re(def) => {
                if let Some(replaced) = bound_re_names.insert(def.name, def) {
                    Diag::span_err(def.span, "generic name used more than once")
                        .child(LeafDiag::span_note(
                            replaced.span,
                            "name previously used here",
                        ))
                        .emit();
                }
            }
            AnyGenericIdent::Ty(def) => {
                if let Some(replaced) = bound_ty_names.insert(def.text, def) {
                    Diag::span_err(def.span, "generic name used more than once")
                        .child(LeafDiag::span_note(
                            replaced.span,
                            "name previously used here",
                        ))
                        .emit();
                }
            }
        }
    }
}
