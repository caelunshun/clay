use crate::{
    base::{Diag, ErrorGuaranteed, HasSpan as _, LeafDiag},
    parse::{
        ast::{
            AstExprPath, AstExprPathKind, AstParamedPath, AstParamedPathSegment, AstPathPartKind,
            AstPathPartKw, AstTyKind,
        },
        token::Ident,
    },
    semantic::{
        lower::{
            entry::{DefinedGenericTy, IntraItemLowerCtxt},
            modules::{FrozenModuleResolver, IsSearchRoot, PathResolver, StepResolveError},
        },
        syntax::{
            AdtCtorUnresolved, AdtItem, EnumVariantItem, FnItem, HirLocal, Item, ItemKind,
            LocalNameIdent, LocalNameSymbol, SigAdtInstance, SigGenericList, SigTraitParamList,
            SigTraitSpec, SigTy, SigTyInner, SigTyKind, TraitItem, TypeAliasItem, TypeGeneric,
        },
    },
    utils::salsa::ValueInternExt,
};
use balsa::{Obj, Session};
use salsa::SalsaValue;

// === Result Definition === //

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum ExprPathResult<'db> {
    Resolved(ExprPathResolution<'db>),
    UnboundLocal(LocalNameIdent<'db>),
    Fail(ErrorGuaranteed),
}

impl<'db> ExprPathResult<'db> {
    pub fn fail_on_unbound_local(
        self,
        s: &'db Session,
    ) -> Result<ExprPathResolution<'db>, ErrorGuaranteed> {
        match self {
            ExprPathResult::Resolved(res) => Ok(res),
            ExprPathResult::UnboundLocal(ident) => Err(Diag::span_err(
                ident.span(s),
                format_args!("`{ident}` not found in scope"),
            )
            .emit()),
            ExprPathResult::Fail(err) => Err(err),
        }
    }

    pub fn as_ident_or_res(
        self,
        s: &'db Session,
        path: &AstExprPath<'db>,
    ) -> Result<ExprPathIdentOrResolution<'db>, ErrorGuaranteed> {
        match self {
            ExprPathResult::Resolved(res) => {
                if let ExprPathResolution::Local(def) = res {
                    Ok(ExprPathIdentOrResolution::Ident(
                        def.r(s).name.with_span(path.span),
                    ))
                } else {
                    Ok(ExprPathIdentOrResolution::Resolution(res))
                }
            }
            ExprPathResult::UnboundLocal(ident) => Ok(ExprPathIdentOrResolution::Ident(ident)),
            ExprPathResult::Fail(err) => Err(err),
        }
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum ExprPathResolution<'db> {
    /// A reference to the `Self` type by itself.
    ResolvedSelfTy,

    /// A reference to a module or perhaps a scope.
    ResolvedModule(Obj<'db, Item<'db>>),

    /// A reference to some resolved ADT with some optional generic parameters.
    ResolvedAdt(Obj<'db, AdtItem<'db>>, SigGenericList<'db>),

    /// A reference to some resolved enum variant with some optional generic parameters.
    ResolvedEnumVariant(Obj<'db, EnumVariantItem<'db>>, SigGenericList<'db>),

    /// A reference to a function item with some optional generic parameters.
    ResolvedFn(Obj<'db, FnItem<'db>>, Option<SigGenericList<'db>>),

    /// A reference to a trait.
    ResolvedTrait(Obj<'db, TraitItem<'db>>, SigTraitParamList<'db>),

    /// A reference to a type alias.
    ResolvedTypeAlias(Obj<'db, TypeAliasItem<'db>>, SigGenericList<'db>),

    /// A reference to a generic type.
    ResolvedGeneric(Obj<'db, TypeGeneric<'db>>),

    /// A reference to a type with some further qualifications for methods or enum variants that
    /// cannot be solved at lowering time. Note that types without further qualifications will be
    /// treated as `Resolved` or `ResolvedSelfTy` to maintain exactly one representation for such
    /// scenarios.
    ///
    /// For example...
    ///
    /// - `Self::new`:
    ///     - `self_ty = This`
    ///     - `as_trait = None`
    ///     - `assoc_name = new`
    ///     - `assoc_args = None`
    /// - `Self::new::<u32>`:
    ///     - `self_ty = This`
    ///     - `as_trait = None`
    ///     - `assoc_name = new`
    ///     - `assoc_args = Some([u32])`
    /// - `<()>::woo`:
    ///     - `self_ty = ()`
    ///     - `as_trait = None`
    ///     - `assoc_name = woo`
    ///     - `assoc_args = None`
    /// - `T::new`:
    ///     - `self_ty = Universal(T)`
    ///     - `as_trait = None`
    ///     - `assoc_name = new`
    ///     - `assoc_args = None`
    /// - `MyTrait::foo`:
    ///     - `self_ty = SigInfer`
    ///     - `as_trait = Some(MyTrait<_>)`
    ///     - `assoc_name = foo`
    ///     - `assoc_args = None`
    /// - `MyTrait::<u32>::foo`:
    ///     - `self_ty = SigInfer`
    ///     - `as_trait = Some(MyTrait<u32>)`
    ///     - `assoc_name = foo`
    ///     - `assoc_args = None`
    ///
    TypeRelative {
        self_ty: SigTy<'db>,
        as_trait: Option<SigTraitSpec<'db>>,
        assoc: TypeRelativeAssoc<'db>,
    },

    /// A reference to a local defined within the current function.
    Local(Obj<'db, HirLocal<'db>>),
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub struct TypeRelativeAssoc<'db> {
    pub name: Ident<'db>,
    pub args: Option<SigGenericList<'db>>,
}

impl<'db> ExprPathResolution<'db> {
    pub fn bare_what(self, s: &'db Session) -> String {
        match self {
            ExprPathResolution::ResolvedSelfTy => "`Self`".to_string(),
            ExprPathResolution::ResolvedModule(def) => def.r(s).bare_category_path(s),
            ExprPathResolution::ResolvedAdt(def, _) => def.r(s).item.r(s).bare_category_path(s),
            ExprPathResolution::ResolvedEnumVariant(def, _) => {
                def.r(s).item.r(s).bare_category_path(s)
            }
            ExprPathResolution::ResolvedFn(def, _) => def.r(s).item.r(s).bare_category_path(s),
            ExprPathResolution::ResolvedTrait(def, _) => def.r(s).item.r(s).bare_category_path(s),
            ExprPathResolution::ResolvedTypeAlias(def, _) => {
                def.r(s).item.r(s).bare_category_path(s)
            }
            ExprPathResolution::ResolvedGeneric(def) => {
                format!("generic type `{}`", def.r(s).ident.text)
            }
            ExprPathResolution::TypeRelative { .. } => "method or enum variant".to_string(),
            ExprPathResolution::Local(def) => match def.r(s).name {
                LocalNameIdent::User(ident) => format!("local variable `{}`", ident.text),
                LocalNameIdent::SelfName(_) => format!("`self`"),
            },
        }
    }
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum ExprPathIdentOrResolution<'db> {
    Ident(LocalNameIdent<'db>),
    Resolution(ExprPathResolution<'db>),
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum PathResolvedValue<'db> {
    Local(Obj<'db, HirLocal<'db>>),
    FnItem(Obj<'db, FnItem<'db>>, Option<SigGenericList<'db>>),
    TypeRelative {
        self_ty: SigTy<'db>,
        as_trait: Option<SigTraitSpec<'db>>,
        assoc: TypeRelativeAssoc<'db>,
    },
    AdtCtorTy(SigTy<'db>),
    AdtCtorEnumVariant(Obj<'db, EnumVariantItem<'db>>, SigGenericList<'db>),
}

impl<'db> ExprPathResolution<'db> {
    pub fn as_value(
        self,
        s: &'db Session,
        path: &AstExprPath<'db>,
    ) -> Option<PathResolvedValue<'db>> {
        if let Some(resolved_ty) = self.as_resolved_ty(s, path) {
            return Some(PathResolvedValue::AdtCtorTy(resolved_ty));
        }

        match self {
            ExprPathResolution::Local(local) => Some(PathResolvedValue::Local(local)),
            ExprPathResolution::ResolvedFn(def, params) => {
                Some(PathResolvedValue::FnItem(def, params))
            }
            ExprPathResolution::TypeRelative {
                self_ty,
                as_trait,
                assoc,
            } => Some(PathResolvedValue::TypeRelative {
                self_ty,
                as_trait,
                assoc,
            }),
            ExprPathResolution::ResolvedEnumVariant(def, params) => {
                Some(PathResolvedValue::AdtCtorEnumVariant(def, params))
            }
            _ => None,
        }
    }

    pub fn as_adt(
        self,
        s: &'db Session,
        path: &AstExprPath<'db>,
    ) -> Option<AdtCtorUnresolved<'db>> {
        if let Some(resolved_ty) = self.as_resolved_ty(s, path) {
            return Some(AdtCtorUnresolved::ResolvedTy(resolved_ty));
        }

        match self {
            ExprPathResolution::ResolvedEnumVariant(def, params) => {
                Some(AdtCtorUnresolved::ResolvedEnumVariant(def, params))
            }
            ExprPathResolution::TypeRelative {
                self_ty,
                as_trait: None,
                assoc: TypeRelativeAssoc { name, args: None },
            } => Some(AdtCtorUnresolved::UnresolvedEnumVariant(self_ty, name)),
            _ => None,
        }
    }

    pub fn as_resolved_ty(self, s: &'db Session, path: &AstExprPath<'db>) -> Option<SigTy<'db>> {
        match self {
            ExprPathResolution::ResolvedSelfTy => Some(
                SigTyInner {
                    span: path.span.to_hashable(),
                    kind: SigTyKind::SelfTy,
                }
                .intern(s),
            ),
            ExprPathResolution::ResolvedAdt(def, params) => Some(
                SigTyInner {
                    span: path.span.to_hashable(),
                    kind: SigTyKind::Adt(SigAdtInstance { def, params }),
                }
                .intern(s),
            ),
            ExprPathResolution::ResolvedTypeAlias(def, params) => Some(
                SigTyInner {
                    span: path.span.to_hashable(),
                    kind: SigTyKind::Alias(def, params),
                }
                .intern(s),
            ),
            ExprPathResolution::ResolvedGeneric(generic) => Some(
                SigTyInner {
                    span: path.span.to_hashable(),
                    kind: SigTyKind::Generic(generic),
                }
                .intern(s),
            ),
            ExprPathResolution::ResolvedModule(_)
            | ExprPathResolution::ResolvedEnumVariant(_, _)
            | ExprPathResolution::ResolvedFn(_, _)
            | ExprPathResolution::ResolvedTrait(_, _)
            | ExprPathResolution::TypeRelative { .. }
            | ExprPathResolution::Local(_) => None,
        }
    }
}

// === Resolution Routine === //

impl<'db> IntraItemLowerCtxt<'db, '_> {
    pub fn resolve_expr_path(&mut self, path: &AstExprPath<'db>) -> ExprPathResult<'db> {
        let s = self.session;

        match &path.kind {
            AstExprPathKind::Bare(path) => self.resolve_bare_expr_path(path),
            AstExprPathKind::SelfTy(_self_kw, None) => {
                ExprPathResult::Resolved(ExprPathResolution::ResolvedSelfTy)
            }
            AstExprPathKind::SelfTy(self_kw, Some(rest)) => {
                let assoc = match self.lower_rest_as_type_relative_assoc(&rest.segments) {
                    Ok(v) => v.unwrap(),
                    Err(err) => return ExprPathResult::Fail(err),
                };

                ExprPathResult::Resolved(ExprPathResolution::TypeRelative {
                    self_ty: SigTyKind::SelfTy.wrap(s, *self_kw),
                    as_trait: None,
                    assoc,
                })
            }
            AstExprPathKind::Qualified(qual, rest) => {
                let self_ty = self.lower_ty(&qual.self_ty);

                let as_trait = qual.as_trait.as_ref().and_then(|for_trait| {
                    let AstTyKind::Name(path, params) = &for_trait.kind else {
                        Diag::span_err(for_trait.span, "expected a trait, found a type").emit();

                        return None;
                    };

                    let Ok(def) = self.resolve_ty_item_path_as_trait(path) else {
                        return None;
                    };

                    let params = self.lower_generics_of_trait_spec_in_fn(
                        def,
                        for_trait.span,
                        params.as_ref(),
                    );

                    Some(SigTraitSpec {
                        span: for_trait.span.to_hashable(),
                        def,
                        params,
                    })
                });

                let assoc = match self.lower_rest_as_type_relative_assoc(&rest.segments) {
                    Ok(v) => v.unwrap(),
                    Err(err) => return ExprPathResult::Fail(err),
                };

                ExprPathResult::Resolved(ExprPathResolution::TypeRelative {
                    self_ty,
                    as_trait,
                    assoc,
                })
            }
            AstExprPathKind::Error(err) => ExprPathResult::Fail(*err),
        }
    }

    pub fn resolve_bare_expr_path(&mut self, path: &AstParamedPath<'db>) -> ExprPathResult<'db> {
        let s = self.session;

        // See whether we can resolve this as a `self` or as a function local.
        let local_like = if let [single_segment] = &path.segments[..]
            && let Some(ident) = single_segment.part.ident()
            && single_segment.args.is_none()
        {
            if let Some(local) = self
                .func_local_names
                .lookup(LocalNameSymbol::User(ident.text))
            {
                return ExprPathResult::Resolved(ExprPathResolution::Local(*local));
            }

            Some(ident)
        } else {
            None
        };

        if let [single_segment] = &path.segments[..]
            && single_segment.part.keyword() == Some(AstPathPartKw::Self_)
        {
            if let Some(args) = &single_segment.args {
                Diag::span_err(args.span, "type arguments are not allowed on `self`").emit();
            }

            return if let Some(local) = self.func_local_names.lookup(LocalNameSymbol::SelfName) {
                ExprPathResult::Resolved(ExprPathResolution::Local(*local))
            } else {
                ExprPathResult::UnboundLocal(LocalNameIdent::SelfName(
                    single_segment.part.span(s).to_hashable(),
                ))
            };
        }

        // See whether we're referring to a generic type.
        if let Some((first, subsequent)) = path.segments.split_first()
            && let Some(ident) = first.part.ident()
            && let Some(&generic) = self.generic_ty_names.lookup(ident.text)
        {
            if let Some(args) = &first.args {
                Diag::span_err(
                    args.span,
                    format_args!(
                        "type arguments are not allowed on generic type `{}`",
                        ident.text,
                    ),
                )
                .emit();
            }

            let DefinedGenericTy::Sig(generic) = generic else {
                unreachable!();
            };

            return match self.lower_rest_as_type_relative_assoc(subsequent) {
                Ok(Some(assoc)) => {
                    let self_ty = SigTyKind::Generic(generic).wrap(s, ident.span);

                    ExprPathResult::Resolved(ExprPathResolution::TypeRelative {
                        self_ty,
                        as_trait: None,
                        assoc,
                    })
                }
                // Errors should fallback to a bare resolved generic.
                Ok(None) | Err(_) => {
                    ExprPathResult::Resolved(ExprPathResolution::ResolvedGeneric(generic))
                }
            };
        }

        // Otherwise, let's resolve a path.
        let mut finger = self.scope;
        let mut resolver = FrozenModuleResolver(s);
        let mut segments = path.segments.iter();
        let mut is_root = IsSearchRoot::Yes;

        while let Some(segment) = segments.next() {
            match resolver.resolve_step_maybe_root(
                &mut is_root,
                self.root,
                self.scope,
                finger,
                segment.part,
            ) {
                Ok(target) => finger = target,
                Err(err @ StepResolveError::NotFound) => {
                    if let Some(local_like) = local_like {
                        return ExprPathResult::UnboundLocal(LocalNameIdent::User(local_like));
                    } else {
                        return ExprPathResult::Fail(err.emit(&resolver, finger, segment.part));
                    }
                }
                Err(err) => {
                    return ExprPathResult::Fail(err.emit(&resolver, finger, segment.part));
                }
            }

            match *finger.r(s).kind {
                ItemKind::Module(_) | ItemKind::Impl(_) => {
                    // (fallthrough)
                }
                ItemKind::EnumVariant(variant) => {
                    return ExprPathResult::Resolved(
                        self.resolve_bare_expr_path_from_enum_variant(
                            variant,
                            None,
                            segment,
                            segments.as_slice(),
                        ),
                    );
                }
                ItemKind::Adt(adt) => {
                    return self.resolve_bare_expr_path_from_adt(adt, segment, segments.as_slice());
                }
                ItemKind::Trait(def) => {
                    return self.resolve_bare_expr_path_from_trait(
                        def,
                        segment,
                        segments.as_slice(),
                    );
                }
                ItemKind::Fn(def) => {
                    return self.resolve_bare_expr_path_from_func(
                        def,
                        segment,
                        segments.as_slice(),
                    );
                }
                ItemKind::TypeAlias(def) => {
                    return self.resolve_bare_expr_path_from_type_alias(
                        def,
                        segment,
                        segments.as_slice(),
                    );
                }
            }

            if let Some(args) = &segment.args {
                Diag::span_err(
                    args.span,
                    format_args!(
                        "{} does not accept generic parameters",
                        finger.r(s).bare_category_path(s),
                    ),
                )
                .emit();

                // (fallthrough)
            }
        }

        ExprPathResult::Resolved(ExprPathResolution::ResolvedModule(finger))
    }

    pub fn resolve_bare_expr_path_from_adt(
        &mut self,
        adt: Obj<'db, AdtItem<'db>>,
        adt_segment: &AstParamedPathSegment<'db>,
        additional_segments: &[AstParamedPathSegment<'db>],
    ) -> ExprPathResult<'db> {
        let s = self.session;
        let mut resolver = FrozenModuleResolver(s);

        let first_generics = adt_segment.args.as_ref().map(|args| {
            self.lower_generics_of_entirely_positional(
                adt.r(s).item,
                adt.r(s).generics,
                args.span,
                &args.list,
            )
        });

        if let Some((first_additional, rest_additional)) = additional_segments.split_first() {
            match resolver.resolve_step_maybe_root(
                &mut IsSearchRoot::No,
                self.root,
                self.scope,
                adt.r(s).item,
                first_additional.part,
            ) {
                Ok(variant) => {
                    let variant = variant
                        .r(s)
                        .kind
                        .as_enum_variant()
                        // Unwrap OK: enums can only contain variants and we pre-validated the path
                        // to avoid path escapes.
                        .unwrap();

                    ExprPathResult::Resolved(self.resolve_bare_expr_path_from_enum_variant(
                        variant,
                        first_generics,
                        first_additional,
                        rest_additional,
                    ))
                }
                Err(StepResolveError::NotFound) => {
                    let self_ty = SigTyKind::Adt(SigAdtInstance {
                        def: adt,
                        params: first_generics.unwrap_or_else(|| {
                            self.synthesize_inferred_generics_for_elision(
                                adt.r(s).generics,
                                None,
                                first_additional.part.span(s),
                            )
                        }),
                    })
                    .wrap(s, adt_segment.part.span(s));

                    let assoc = match self.lower_rest_as_type_relative_assoc(additional_segments) {
                        // Unwrap OK: `additional_segments` is non-empty.
                        Ok(v) => v.unwrap(),
                        Err(err) => return ExprPathResult::Fail(err),
                    };

                    ExprPathResult::Resolved(ExprPathResolution::TypeRelative {
                        self_ty,
                        as_trait: None,
                        assoc,
                    })
                }
                Err(err) => {
                    ExprPathResult::Fail(err.emit(&resolver, adt.r(s).item, first_additional.part))
                }
            }
        } else {
            let generics = first_generics.unwrap_or_else(|| {
                self.synthesize_inferred_generics_for_elision(
                    adt.r(s).generics,
                    None,
                    adt_segment.part.span(s),
                )
            });

            ExprPathResult::Resolved(ExprPathResolution::ResolvedAdt(adt, generics))
        }
    }

    pub fn resolve_bare_expr_path_from_enum_variant(
        &mut self,
        variant: Obj<'db, EnumVariantItem<'db>>,
        first_generics: Option<SigGenericList<'db>>,
        variant_segment: &AstParamedPathSegment<'db>,
        additional_segments: &[AstParamedPathSegment<'db>],
    ) -> ExprPathResolution<'db> {
        let s = self.session;
        let resolver = FrozenModuleResolver(s);

        if let Some(further) = additional_segments.first() {
            StepResolveError::NotFound.emit(&resolver, variant.r(s).item, further.part);
        }

        let adt = variant.r(s).adt(s);

        let second_generics = variant_segment.args.as_ref().map(|args| {
            self.lower_generics_of_entirely_positional(
                adt.r(s).item,
                adt.r(s).generics,
                args.span,
                &args.list,
            )
        });

        if let (Some(first_generics), Some(second_generics)) = (first_generics, second_generics) {
            Diag::span_err(
                second_generics.segment_span.inner(),
                "generic parameters for `enum` specified more than once",
            )
            .child(LeafDiag::span_note(
                first_generics.segment_span.inner(),
                "generics first specified here",
            ))
            .emit();
        }

        let generics = first_generics.or(second_generics).unwrap_or_else(|| {
            self.synthesize_inferred_generics_for_elision(
                adt.r(s).generics,
                None,
                variant_segment.part.span(s),
            )
        });

        ExprPathResolution::ResolvedEnumVariant(variant, generics)
    }

    pub fn resolve_bare_expr_path_from_trait(
        &mut self,
        def: Obj<'db, TraitItem<'db>>,
        def_segment: &AstParamedPathSegment<'db>,
        segments: &[AstParamedPathSegment<'db>],
    ) -> ExprPathResult<'db> {
        let s = self.session;

        let as_trait_generics = self.lower_generics_of_trait_spec_in_fn(
            def,
            def_segment.part.span(s),
            def_segment.args.as_deref(),
        );

        let Ok(Some(assoc)) = self.lower_rest_as_type_relative_assoc(segments) else {
            return ExprPathResult::Resolved(ExprPathResolution::ResolvedTrait(
                def,
                as_trait_generics,
            ));
        };

        let self_ty = SigTyKind::Infer.wrap(s, def_segment.part.span(s));

        ExprPathResult::Resolved(ExprPathResolution::TypeRelative {
            self_ty,
            as_trait: Some(SigTraitSpec {
                span: def_segment.part.span(s).to_hashable(),
                def,
                params: as_trait_generics,
            }),
            assoc,
        })
    }

    pub fn resolve_bare_expr_path_from_type_alias(
        &mut self,
        def: Obj<'db, TypeAliasItem<'db>>,
        def_segment: &AstParamedPathSegment<'db>,
        segments: &[AstParamedPathSegment<'db>],
    ) -> ExprPathResult<'db> {
        let s = self.session;

        let params = self.lower_generics_of_entirely_positional(
            def.r(s).item,
            def.r(s).generics,
            def_segment.part.span(s),
            def_segment.args.as_ref().map_or(&[][..], |v| &v.list),
        );

        let Ok(Some(assoc)) = self.lower_rest_as_type_relative_assoc(segments) else {
            return ExprPathResult::Resolved(ExprPathResolution::ResolvedTypeAlias(def, params));
        };

        ExprPathResult::Resolved(ExprPathResolution::TypeRelative {
            self_ty: SigTyKind::Alias(def, params).wrap(s, def_segment.part.span(s)),
            as_trait: None,
            assoc,
        })
    }

    pub fn resolve_bare_expr_path_from_func(
        &mut self,
        def: Obj<'db, FnItem<'db>>,
        def_segment: &AstParamedPathSegment<'db>,
        segments: &[AstParamedPathSegment<'db>],
    ) -> ExprPathResult<'db> {
        let s = self.session;

        if let Some(extra_segment) = segments.first() {
            Diag::span_err(
                extra_segment.part.span(s),
                "function cannot be accessed like a module",
            )
            .emit();
        }

        let generics = def_segment.args.as_ref().map(|args| {
            self.lower_generics_of_entirely_positional(
                def.r(s).item,
                def.r(s).def.r(s).generics,
                args.span,
                &args.list,
            )
        });

        ExprPathResult::Resolved(ExprPathResolution::ResolvedFn(def, generics))
    }

    pub fn lower_rest_as_type_relative_assoc(
        &mut self,
        rest: &[AstParamedPathSegment<'db>],
    ) -> Result<Option<TypeRelativeAssoc<'db>>, ErrorGuaranteed> {
        let s = self.session;
        let segment = match rest {
            [] => {
                return Ok(None);
            }
            [segment] => segment,
            [segment, extra_segment, ..] => {
                Diag::span_err(
                    extra_segment.part.span(s),
                    "method or enum variant cannot be accessed like a module",
                )
                .emit();

                segment
            }
        };

        let name = match segment.part.kind() {
            AstPathPartKind::Keyword(span, kw) => {
                return Err(Diag::span_err(
                    span,
                    format_args!(
                        "`{}` can only be applied to a module, not a type",
                        kw.kw().str()
                    ),
                )
                .emit());
            }
            AstPathPartKind::Regular(name) => name,
        };

        Ok(Some(TypeRelativeAssoc {
            name,
            args: self.lower_type_relative_generics(segment.args.as_deref()),
        }))
    }
}
