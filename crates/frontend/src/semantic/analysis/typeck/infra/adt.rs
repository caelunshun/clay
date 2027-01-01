use crate::{
    base::{Diag, ErrorGuaranteed, Span},
    hir_builder::resolver::{BaseModuleTree, FrozenModuleTree, PathFmtMode},
    semantic::{analysis::typeck::driver::BodyCtxt, infer::ClausePrettyFmtOpts},
    syntax::{
        ast::Ident,
        defs::{AdtBody, AdtBodyExt as _, AdtCtor, AdtCtorFieldIdx, DefIdPathExt, DefIdWrapper},
        func::AdtCtorUnresolved,
        types::{AdtCtorInstance, AdtInstance, SigAdtInstance, Ty, TyKind},
    },
    utils::{
        format::{SimpleListFormatGlue, format_list},
        salsa::{ValueIntern as _, ValueInternExt as _},
    },
};
use balsa::Obj;
use clay_core::FastHashMap;
use hashbrown::hash_map;

// TODO: Can we support late-bound ctors too?

impl BodyCtxt<'_, '_> {
    pub fn resolve_adt_ctor(
        &mut self,
        span: Span,
        ctor: AdtCtorUnresolved,
    ) -> Result<AdtCtorInstance, ErrorGuaranteed> {
        let s = self.session();

        let import_env = self.import_env;

        match ctor {
            AdtCtorUnresolved::ResolvedTy(ty) => {
                let ty = self.ccx_mut().import_here(import_env, ty);

                self.resolve_ty_as_adt_ctor_instance(span, ty)
            }
            AdtCtorUnresolved::ResolvedEnumVariant(def, args) => Ok(AdtCtorInstance {
                def: def.ctor(s),
                params: self
                    .ccx_mut()
                    .importer_here(import_env)
                    .import_adt(SigAdtInstance {
                        def: def.ctor(s).r(s).owner.item(s),
                        params: args,
                    })
                    .report_loud()
                    .params,
            }),
            AdtCtorUnresolved::UnresolvedEnumVariant(enum_ty, variant_name) => {
                let enum_ty = self.ccx_mut().import_here(import_env, enum_ty);

                let enum_instance = self.resolve_ty_as_adt_instance(span, enum_ty)?;

                let def = match enum_instance.def.body(s) {
                    AdtBody::Enum(def) => def,
                    AdtBody::Struct(_) => {
                        return Err(Diag::span_err(
                            variant_name.span,
                            "unexpected path segment after struct",
                        )
                        .emit());
                    }
                };

                let Some(&def_idx) = def.r(s).by_name.get(&variant_name.text) else {
                    return Err(Diag::span_err(variant_name.span, "unknown enum variant").emit());
                };

                let def = (*def.r(s).variants)[def_idx];

                Ok(AdtCtorInstance {
                    def: *def.r(s).ctor,
                    params: enum_instance.params,
                })
            }
        }
    }

    pub fn adt_ctor_to_instance_ty(&self, ctor: AdtCtorInstance) -> Ty {
        let s = self.session();

        TyKind::Adt(AdtInstance {
            def: ctor.def.r(s).owner.item(s),
            params: ctor.params,
        })
        .intern(s)
    }

    pub fn resolve_ty_as_adt_ctor_instance(
        &mut self,
        span: Span,
        ty: Ty,
    ) -> Result<AdtCtorInstance, ErrorGuaranteed> {
        let s = self.session();

        let instance = self.resolve_ty_as_adt_instance(span, ty)?;
        let def = match instance.def.body(s) {
            AdtBody::Struct(def) => *def.r(s).ctor,
            AdtBody::Enum(_) => {
                return Err(Diag::span_err(span, "expected enum variant, got bare enum").emit());
            }
        };

        Ok(AdtCtorInstance {
            def,
            params: instance.params,
        })
    }

    pub fn resolve_ty_as_adt_instance(
        &mut self,
        span: Span,
        ty: Ty,
    ) -> Result<AdtInstance, ErrorGuaranteed> {
        let s = self.session();

        match *self.ccx_mut().peel_ty_infer_var_after_poll(ty).r(s) {
            TyKind::Adt(instance) => Ok(instance),

            TyKind::Simple(..)
            | TyKind::Reference(..)
            | TyKind::Trait(..)
            | TyKind::Tuple(..)
            | TyKind::FnDef(..)
            | TyKind::InferVar(..)
            | TyKind::Universal(..) => Err(Diag::span_err(
                span,
                format_args!(
                    "expected ADT constructor; got `{}`",
                    self.ccx.pretty(ClausePrettyFmtOpts::default()).ty(ty),
                ),
            )
            .emit()),

            TyKind::HrtbVar(..) | TyKind::HrtbProjection(..) => unreachable!(),

            TyKind::Error(err) => Err(err),
        }
    }

    pub fn check_tuple_ctor_visibilities(
        &mut self,
        span: Span,
        ctor: AdtCtorInstance,
    ) -> Result<(), ErrorGuaranteed> {
        let s = self.session();
        let path_fmt_opts = PathFmtMode::PUBLIC_FOR_DIAG.to_opts(Some(self.def.as_def_id()));

        let offending_fields = ctor
            .def
            .r(s)
            .fields
            .iter()
            .filter(|field| !FrozenModuleTree(s).is_visible(self.item().as_def_id(), field.vis))
            .collect::<Vec<_>>();

        if offending_fields.is_empty() {
            Ok(())
        } else {
            Err(Diag::span_err(
                span,
                format_args!(
                    "tuple constructor for {} is not visible to {} because field{} {} {} \
                             inaccessible",
                    ctor.def.r(s).owner.bare_identified_what(s, path_fmt_opts),
                    self.item().bare_what_path(s, path_fmt_opts),
                    if offending_fields.len() == 1 { "" } else { "s" },
                    format_list(
                        offending_fields
                            .iter()
                            .map(|v| format!("`{}`", v.idx.raw())),
                        SimpleListFormatGlue::AND_LIST,
                    ),
                    if offending_fields.len() == 1 {
                        "is"
                    } else {
                        "are"
                    },
                ),
            )
            .emit())
        }
    }

    pub fn match_up_ctor_members<T>(
        &self,
        ctor: Obj<AdtCtor>,
        fields: Vec<(Ident, T)>,
        deny_missing: Option<Span>,
    ) -> Vec<(AdtCtorFieldIdx, T)> {
        let s = self.session();
        let path_fmt_opts = PathFmtMode::PUBLIC_FOR_DIAG.to_opts(Some(self.def.as_def_id()));

        let name_map = ctor.r(s).syntax.unwrap_names();

        let mut mentions = FastHashMap::default();
        let mut accum = Vec::new();

        for (name, value) in fields {
            let Some(&resolved_idx) = name_map.get(&name.text) else {
                Diag::span_err(
                    name.span,
                    format_args!(
                        "{} does not have field `{}`",
                        ctor.r(s).owner.bare_identified_what(s, path_fmt_opts),
                        name.text
                    ),
                )
                .emit();

                continue;
            };

            if !FrozenModuleTree(s)
                .is_visible(self.item().as_def_id(), ctor.r(s).fields[resolved_idx].vis)
            {
                Diag::span_err(
                    name.span,
                    format_args!(
                        "field `{}` is not visible to {}",
                        name.text,
                        self.item().bare_what_path(s, path_fmt_opts),
                    ),
                )
                .emit();
            }

            match mentions.entry(resolved_idx) {
                hash_map::Entry::Vacant(entry) => {
                    entry.insert(name.span);
                }
                hash_map::Entry::Occupied(entry) => {
                    Diag::anon_err(format_args!("field `{}` used more than once", name.text))
                        .primary(name.span, "used here again")
                        .secondary(*entry.get(), "first used here")
                        .emit();

                    continue;
                }
            }

            accum.push((resolved_idx, value));
        }

        if let Some(deny_missing) = deny_missing
            && ctor.r(s).fields.len() != accum.len()
        {
            let mut missing_field_list = Vec::new();

            for (idx, field_info) in ctor.r(s).fields.iter_enumerated() {
                if mentions.contains_key(&idx) {
                    continue;
                }

                missing_field_list.push(field_info.ident.unwrap().text);
            }

            Diag::span_err(
                deny_missing,
                format_args!(
                    "{} is missing field{}: {}",
                    ctor.r(s).owner.bare_identified_what(s, path_fmt_opts),
                    if missing_field_list.len() == 1 {
                        ""
                    } else {
                        "s"
                    },
                    format_list(missing_field_list, SimpleListFormatGlue::AND_LIST,),
                ),
            )
            .emit();
        }

        accum
    }
}
