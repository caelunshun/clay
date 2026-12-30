use crate::{
    base::{ErrorGuaranteed, HasSpan, Span, Symbol},
    list_intern,
    syntax::{
        ast::{Ident, Lifetime},
        defs::{AdtCtor, AdtCtorOwner, AdtId, FnId, ImplId, TraitId, TypeAliasId},
        types::{
            DebruijnMap, DynSiteIdx, HrtbDebruijn, Mutability, RelationDirection, SimpleTyKind,
            TyOrReKind,
        },
    },
    utils::{
        format::{SimpleListFormatGlue, format_list_into},
        salsa::{ListIntern, ValueIntern as _, ValueInternExt},
    },
    value_intern,
};
use balsa::{LateInit, Obj, ObjBuilder, Session};
use derive_where::derive_where;
use salsa::Database;
use std::{
    cell::RefCell,
    fmt::{self, Debug, Display},
};

// === Type === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigGenericList {
    pub segment_span: Span,
    pub elems: SigTyOrReList,
}

list_intern! {
    pub SigTyOrReList = SigTyOrRe;
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub enum SigTyOrRe {
    Re(SigRe),
    Ty(SigTy),
}

impl fmt::Debug for SigTyOrRe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SigTyOrRe::Re(re) => re.fmt(f),
            SigTyOrRe::Ty(ty) => ty.fmt(f),
        }
    }
}

impl SigTyOrRe {
    pub fn span(self, s: &Session) -> Span {
        match self {
            SigTyOrRe::Re(re) => re.span,
            SigTyOrRe::Ty(ty) => ty.r(s).span,
        }
    }
}

impl SigTyOrRe {
    pub fn kind(self) -> TyOrReKind {
        match self {
            SigTyOrRe::Re(_) => TyOrReKind::Re,
            SigTyOrRe::Ty(_) => TyOrReKind::Ty,
        }
    }

    pub fn as_re(self) -> Option<SigRe> {
        match self {
            SigTyOrRe::Re(v) => Some(v),
            SigTyOrRe::Ty(_) => None,
        }
    }

    pub fn as_ty(self) -> Option<SigTy> {
        match self {
            SigTyOrRe::Ty(v) => Some(v),
            SigTyOrRe::Re(_) => None,
        }
    }

    pub fn unwrap_re(self) -> SigRe {
        self.as_re().unwrap()
    }

    pub fn unwrap_ty(self) -> SigTy {
        self.as_ty().unwrap()
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigRe {
    pub span: Span,
    pub kind: SigReKind,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum SigReKind {
    /// The top region type. Essentially, this pointer is either managed by the garbage collector or
    /// lives for the entire duration of the program.
    Gc,

    /// A higher-ranked region variable within an HRTB binder (e.g. the `'a` in the type `Foo<'a>`
    /// in the clause `for<'a> Foo<'a>`).
    HrtbVar(HrtbDebruijn),

    /// An internal lifetime parameter within the body.
    Infer,

    /// An instantiated generic lifetime parameter.
    Generic(Obj<RegionGeneric>),

    Error(ErrorGuaranteed),
}

impl SigReKind {
    pub fn wrap(self, span: Span) -> SigRe {
        SigRe { span, kind: self }
    }
}

value_intern! {
    pub SigTy = SigTyInner;
}

list_intern! {
    pub SigTyList = SigTy;
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigTyInner {
    pub span: Span,
    pub kind: SigTyKind,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum SigTyKind {
    /// The `Self` type.
    SelfTy,

    /// A reference to a type-generic.
    Generic(Obj<TypeGeneric>),

    /// A universal obtained by calling `.use` on a `dyn Trait`-object. The actual universals are
    /// spawned by the consumer of the inference context and passed as part of the import
    /// environment so that it can substitute them in for `UsedDyn` instances. Export logic,
    /// meanwhile, automatically turns universals with a `UniversalTyRootSourceInfo` of `UsedDyn`
    /// into such a `UsedDyn` instance.
    UsedDyn(DynSiteIdx),

    /// A request to create an inference variable (e.g. `_`).
    Infer,

    /// A request to expand a type alias.
    Alias(TypeAliasId, SigGenericList),

    /// A request to expand a projection of a trait.
    Project(SigProjectType),

    /// A simple primitive non-composite type living for `'gc`.
    Simple(SimpleTyKind),

    /// A reference type.
    Reference(SigRe, Mutability, SigTy),

    /// An instantiation of an ADT.
    Adt(SigAdtInstance),

    /// A `&'re dyn Trait` object.
    Trait(SigRe, Mutability, SigTraitClauseList),

    /// A tuple.
    Tuple(SigTyList),

    /// A higher-ranked type variable within an HRTB binder (e.g. the `T` in the type `Foo<T>` in
    /// the clause `for<T> Foo<T>`).
    HrtbVar(HrtbDebruijn),

    /// A reference to a function instance. Generally only present in exported types.
    FnDef(SigFnInstance),

    Error(ErrorGuaranteed),
}

impl SigTyKind {
    pub fn wrap(self, s: &Session, span: Span) -> SigTy {
        SigTyInner { span, kind: self }.intern(s)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigAdtInstance {
    pub def: AdtId,
    pub params: SigGenericList,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigFnInstance {
    pub span: Span,
    pub owner: SigFnOwner,
    pub early_args: Option<SigGenericList>,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum SigFnOwner {
    Item(FnId),
    Trait {
        instance: SigTraitSpec,
        self_ty: SigTy,
        method_idx: u32,
    },
    Inherent {
        self_ty: SigTy,
        block: ImplId,
        method_idx: u32,
    },
    AdtCtor(Obj<AdtCtor>),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigProjectType {
    pub target: SigTy,
    pub as_spec: SigTraitSpec,
    pub assoc_span: Span,
    pub assoc_idx: u32,
}

// === Trait === //

/// A trait clause with multiple parts (e.g. `'a + Foo<u32> + Bar<Item = Baz>`).
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigTraitClauseList {
    pub span: Span,
    pub elems: SigTraitClauseListInner,
}

list_intern! {
    pub SigTraitClauseListInner = SigTraitClause;
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigTraitClause {
    pub span: Span,
    pub kind: SigTraitClauseKind,
}

/// A single trait clause (e.g. `'a` or `Trait<'re1, Ty1, Ty2, AssocA = Ty3, AssocC = Ty4>`).
#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum SigTraitClauseKind {
    Outlives(RelationDirection, SigTyOrRe),
    Trait(SigHrtbBinder),
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigHrtbBinder {
    pub defs_span: Span,
    pub defs: SigHrtbDebruijnDefList,
    pub inner: SigTraitSpec,
}

list_intern! {
    pub SigHrtbDebruijnDefList = SigHrtbDebruijnDef;
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigHrtbDebruijnDef {
    pub span: Span,
    pub name: Symbol,
    pub kind: TyOrReKind,
    pub clauses: SigTraitClauseList,
}

list_intern! {
    pub SigTraitParamList = SigTraitParam;
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigTraitParam {
    pub span: Span,
    pub kind: SigTraitParamKind,
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum SigTraitParamKind {
    Equals(SigTyOrRe),
    Unspecified(SigTraitClauseList),
}

impl SigTraitParamKind {
    pub fn wrap(self, span: Span) -> SigTraitParam {
        SigTraitParam { span, kind: self }
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigTraitSpec {
    pub span: Span,
    pub def: TraitId,
    pub params: SigTraitParamList,
}

impl fmt::Debug for SigTraitSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|s| {
            f.debug_struct("TraitSpec")
                .field("def", &self.def.r(s).item.r(s).name.unwrap().text)
                .field("params", &self.params)
                .finish()
        })
    }
}

#[derive(Copy, Clone, Hash, Eq, PartialEq)]
pub struct SigTraitInstance {
    pub span: Span,
    pub def: TraitId,
    pub params: SigGenericList,
}

impl fmt::Debug for SigTraitInstance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Session::with_attached(|s| {
            f.debug_struct("TraitInstance")
                .field("def", &self.def.r(s).item.r(s).name.unwrap().text)
                .field("params", &self.params)
                .finish()
        })
    }
}

// === Generics === //

/// A container for a list of generics which can be substituted all at once.
#[derive(Debug, Clone, Default)]
pub struct GenericBinder {
    pub defs: Vec<AnyGeneric>,
}

balsa::obj_pointee!(GenericBinder => [no_eq]);

impl GenericBinder {
    pub fn seal(self, builder: &ObjBuilder<'_>) -> Obj<GenericBinder> {
        let s = builder.session();
        let binder = self.alloc_obj(builder);

        for (i, generic) in binder.r(s).defs.iter().enumerate() {
            LateInit::init(
                match generic {
                    AnyGeneric::Re(generic) => &generic.r(s).binder,
                    AnyGeneric::Ty(generic) => &generic.r(s).binder,
                },
                PosInBinder {
                    def: binder,
                    idx: i as u32,
                },
            );
        }

        binder
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum AnyGeneric {
    Re(Obj<RegionGeneric>),
    Ty(Obj<TypeGeneric>),
}

impl AnyGeneric {
    pub fn kind(self) -> TyOrReKind {
        match self {
            AnyGeneric::Re(_) => TyOrReKind::Re,
            AnyGeneric::Ty(_) => TyOrReKind::Ty,
        }
    }

    pub fn ident(self, s: &Session) -> AnyGenericIdent {
        match self {
            AnyGeneric::Re(def) => AnyGenericIdent::Re(def.r(s).lifetime),
            AnyGeneric::Ty(def) => AnyGenericIdent::Ty(def.r(s).ident),
        }
    }

    pub fn as_re(self) -> Option<Obj<RegionGeneric>> {
        match self {
            AnyGeneric::Re(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_ty(self) -> Option<Obj<TypeGeneric>> {
        match self {
            AnyGeneric::Ty(v) => Some(v),
            _ => None,
        }
    }

    pub fn unwrap_re(self) -> Obj<RegionGeneric> {
        self.as_re().unwrap()
    }

    pub fn unwrap_ty(self) -> Obj<TypeGeneric> {
        self.as_ty().unwrap()
    }

    pub fn binder(self, s: &Session) -> PosInBinder {
        match self {
            AnyGeneric::Re(re) => *re.r(s).binder,
            AnyGeneric::Ty(ty) => *ty.r(s).binder,
        }
    }

    pub fn clauses(self, s: &Session) -> SigTraitClauseList {
        match self {
            AnyGeneric::Re(re) => re.r(s).clauses.r(s),
            AnyGeneric::Ty(ty) => ty.r(s).clauses.r(s),
        }
    }

    pub fn span(self, s: &Session) -> Span {
        match self {
            AnyGeneric::Re(v) => v.r(s).span,
            AnyGeneric::Ty(v) => v.r(s).span,
        }
    }
}

#[derive_where(Debug)]
#[derive(Clone)]
pub struct RegionGeneric {
    #[derive_where(skip)]
    pub span: Span,
    pub lifetime: Lifetime,
    #[derive_where(skip)]
    pub binder: LateInit<PosInBinder>,
    pub clauses: GenericClauseHolder,
}

balsa::obj_pointee!(RegionGeneric => [no_eq]);

#[derive_where(Debug)]
#[derive(Clone)]
pub struct TypeGeneric {
    #[derive_where(skip)]
    pub span: Span,
    pub ident: Ident,
    #[derive_where(skip)]
    pub binder: LateInit<PosInBinder>,
    pub clauses: GenericClauseHolder,
}

balsa::obj_pointee!(TypeGeneric => [no_eq]);

#[salsa::tracked(debug, no_lifetime)]
pub struct GenericClauseHolder {}

balsa::split_query! {
    pub tracked[returns(copy), specify] fn resolve_generic_clause_holder(
        db: &dyn Database,
        holder: GenericClauseHolder,
    ) -> SigTraitClauseList;
}

impl GenericClauseHolder {
    pub fn r(self, s: &Session) -> SigTraitClauseList {
        resolve_generic_clause_holder(s.db(), self)
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub struct PosInBinder {
    pub def: Obj<GenericBinder>,
    pub idx: u32,
}

#[derive(Debug, Copy, Clone)]
pub enum AnyGenericIdent {
    Re(Lifetime),
    Ty(Ident),
}

impl HasSpan for AnyGenericIdent {
    fn span(&self) -> Span {
        match self {
            AnyGenericIdent::Re(v) => v.span,
            AnyGenericIdent::Ty(v) => v.span,
        }
    }
}

impl AnyGenericIdent {
    pub fn text(self) -> Symbol {
        match self {
            AnyGenericIdent::Re(lifetime) => lifetime.name,
            AnyGenericIdent::Ty(ident) => ident.text,
        }
    }
}

// === Pretty === //

#[derive(Clone)]
pub struct SigPrettyFmt<'a> {
    pub session: &'a Session,
    pub binders: RefCell<DebruijnMap<SigHrtbDebruijnDef>>,
}

impl<'a> SigPrettyFmt<'a> {
    pub fn new(session: &'a Session) -> Self {
        Self {
            session,
            binders: RefCell::default(),
        }
    }

    pub fn session(&self) -> &'a Session {
        self.session
    }

    pub fn generic_params(&self, params: SigGenericList) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            if !params.elems.r(s).is_empty() {
                write!(f, "<{}>", self.ty_or_re_list(params.elems))
            } else {
                Ok(())
            }
        })
    }

    pub fn ty_or_re_list(&self, v: SigTyOrReList) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            format_list_into(
                f,
                v.r(s).iter().map(|&v| self.ty_or_re(v)),
                SimpleListFormatGlue::COMMA_LIST,
            )
        })
    }

    pub fn ty_list(&self, v: SigTyList) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            format_list_into(
                f,
                v.r(s).iter().map(|&v| self.ty(v)),
                SimpleListFormatGlue::COMMA_LIST,
            )
        })
    }

    pub fn ty_or_re(&self, v: SigTyOrRe) -> impl fmt::Display {
        fmt::from_fn(move |f| match v {
            SigTyOrRe::Re(v) => self.re(v).fmt(f),
            SigTyOrRe::Ty(v) => self.ty(v).fmt(f),
        })
    }

    pub fn re(&self, re: SigRe) -> impl fmt::Display {
        fmt::from_fn(move |f| match re.kind {
            SigReKind::Gc => f.write_str("'gc"),
            SigReKind::HrtbVar(debruijn) => self.debruijn(debruijn).fmt(f),
            SigReKind::Infer => f.write_str("'_"),
            SigReKind::Generic(generic) => self.re_generic(generic).fmt(f),
            SigReKind::Error(_err) => f.write_str("'{error}"),
        })
    }

    pub fn ty(&self, ty: SigTy) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            match ty.r(s).kind {
                SigTyKind::SelfTy => f.write_str("Self"),
                SigTyKind::Generic(generic) => self.ty_generic(generic).fmt(f),
                SigTyKind::UsedDyn(site) => write!(f, "dyn.use#{}", site.index()),
                SigTyKind::Infer => f.write_str("_"),
                SigTyKind::Alias(item, generics) => {
                    write!(
                        f,
                        "{}{}",
                        self.item(item.r(s).item),
                        self.generic_params(generics)
                    )
                }
                SigTyKind::Project(project) => self.project(project).fmt(f),
                SigTyKind::Simple(kind) => self.simple_ty(kind).fmt(f),
                SigTyKind::Reference(re, muta, ty) => {
                    write!(
                        f,
                        "&{}{} {}",
                        self.re(re),
                        muta.opt_space_qual(),
                        self.ty(ty)
                    )
                }
                SigTyKind::Adt(adt) => self.adt(adt).fmt(f),
                SigTyKind::Trait(re, muta, clauses) => {
                    write!(
                        f,
                        "&{}{} dyn {}",
                        self.re(re),
                        muta.opt_space_qual(),
                        self.trait_clause_list(clauses),
                    )
                }
                SigTyKind::Tuple(elems) => {
                    if let [unique] = elems.r(s) {
                        write!(f, "({},)", self.ty(*unique))
                    } else {
                        write!(f, "({})", self.ty_list(elems))
                    }
                }
                SigTyKind::HrtbVar(debruijn) => self.debruijn(debruijn).fmt(f),
                SigTyKind::FnDef(instance) => self.fn_instance(instance).fmt(f),
                SigTyKind::Error(_err) => f.write_str("{error}"),
            }
        })
    }

    pub fn simple_ty(&self, ty: SimpleTyKind) -> impl fmt::Display {
        fmt::from_fn(move |f| ty.fmt(f))
    }

    pub fn adt(&self, adt: SigAdtInstance) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            write!(
                f,
                "{}{}",
                self.item(adt.def.r(s).item),
                self.generic_params(adt.params)
            )
        })
    }

    pub fn fn_instance(&self, fn_instance: SigFnInstance) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            self.fn_owner(fn_instance.owner).fmt(f)?;

            if let Some(generics) = fn_instance.early_args {
                self.generic_params(generics).fmt(f)?;
            }

            Ok(())
        })
    }

    pub fn fn_owner(&self, fn_owner: SigFnOwner) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            f.write_str("fn @ ")?;

            match fn_owner {
                SigFnOwner::Item(def) => self.item(def).fmt(f),
                SigFnOwner::Trait {
                    instance,
                    self_ty,
                    method_idx,
                } => {
                    write!(
                        f,
                        "<{} as {}>::{}",
                        self.ty(self_ty),
                        self.trait_spec(instance),
                        instance.def.r(s).methods[method_idx as usize]
                            .r(s)
                            .name
                            .text,
                    )
                }
                SigFnOwner::Inherent {
                    self_ty,
                    block,
                    method_idx,
                } => write!(
                    f,
                    "<{}>::{}",
                    self.ty(self_ty),
                    block.r(s).methods[method_idx as usize]
                        .unwrap()
                        .r(s)
                        .name
                        .text,
                ),
                SigFnOwner::AdtCtor(ctor) => match ctor.r(s).owner {
                    AdtCtorOwner::Struct(def) => {
                        write!(f, "{}", self.item(def.r(s).adt.r(s).item))
                    }
                    AdtCtorOwner::EnumVariant(def) => {
                        write!(
                            f,
                            "{}::{}",
                            self.item(def.r(s).body.r(s).adt.r(s).item),
                            def.r(s).ident.text,
                        )
                    }
                },
            }
        })
    }

    pub fn project(&self, project: SigProjectType) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            let SigProjectType {
                target,
                as_spec: spec,
                assoc_span: _,
                assoc_idx,
            } = project;

            write!(
                f,
                "<{} as {}>::{}",
                self.ty(target),
                self.trait_spec(spec),
                spec.def.r(s).generics.r(s).defs[assoc_idx as usize]
                    .ident(s)
                    .text(),
            )
        })
    }

    pub fn trait_spec(&self, spec: SigTraitSpec) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            let SigTraitSpec {
                span: _,
                def,
                params,
            } = spec;

            self.item(def.r(s).item).fmt(f)?;

            let mut params = params
                .r(s)
                .iter()
                .zip(&def.r(s).generics.r(s).defs)
                .enumerate()
                .filter(|(_idx, (para, _generic))| match para.kind {
                    SigTraitParamKind::Equals(_) => true,
                    SigTraitParamKind::Unspecified(clauses) => !clauses.elems.r(s).is_empty(),
                })
                .map(|(idx, (para, generic))| {
                    fmt::from_fn(move |f| match para.kind {
                        SigTraitParamKind::Equals(v) => {
                            if idx < *def.r(s).regular_generic_count as usize {
                                self.ty_or_re(v).fmt(f)
                            } else {
                                write!(f, "{} = {}", generic.ident(s).text(), self.ty_or_re(v))
                            }
                        }
                        SigTraitParamKind::Unspecified(list) => {
                            write!(
                                f,
                                "{}: {}",
                                generic.ident(s).text(),
                                self.trait_clause_list(list),
                            )
                        }
                    })
                })
                .peekable();

            if params.peek().is_none() {
                return Ok(());
            }

            f.write_str("<")?;
            format_list_into(f, params, SimpleListFormatGlue::COMMA_LIST)?;
            f.write_str(">")?;

            Ok(())
        })
    }

    pub fn trait_clause_list(&self, clauses: SigTraitClauseList) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            format_list_into(
                f,
                clauses.elems.r(s).iter().map(|&v| self.trait_clause(v)),
                SimpleListFormatGlue::PLUS_LIST,
            )
        })
    }

    pub fn trait_clause(&self, clause: SigTraitClause) -> impl fmt::Display {
        fmt::from_fn(move |f| match clause.kind {
            SigTraitClauseKind::Outlives(dir, other) => {
                write!(f, "&{} {}", dir.kw(), self.ty_or_re(other))
            }
            SigTraitClauseKind::Trait(binder) => self.hrtb_binder(binder).fmt(f),
        })
    }

    pub fn hrtb_binder(&self, binder: SigHrtbBinder) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            let SigHrtbBinder {
                defs_span: _,
                defs,
                inner,
            } = binder;

            let to_pop = self.binders.borrow_mut().push(defs.r(s).iter().copied());

            if !defs.r(s).is_empty() {
                f.write_str("for<")?;
                format_list_into(
                    f,
                    defs.r(s).iter().map(|&v| self.hrtb_debruijn_def(v)),
                    SimpleListFormatGlue::COMMA_LIST,
                )?;
                f.write_str("> ")?;
            }

            self.trait_spec(inner).fmt(f)?;

            self.binders.borrow_mut().pop(to_pop);

            Ok(())
        })
    }

    pub fn hrtb_debruijn_def(&self, def: SigHrtbDebruijnDef) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();

            self.hrtb_debruijn_name(def).fmt(f)?;

            if !def.clauses.elems.r(s).is_empty() {
                f.write_str(": ")?;
                self.trait_clause_list(def.clauses).fmt(f)?;
            }

            Ok(())
        })
    }

    pub fn hrtb_debruijn_name(&self, def: SigHrtbDebruijnDef) -> impl fmt::Display {
        fmt::from_fn(move |f| match def.kind {
            TyOrReKind::Re => {
                write!(f, "'{}", def.name)
            }
            TyOrReKind::Ty => {
                write!(f, "{}", def.name)
            }
        })
    }

    pub fn re_generic(&self, re: Obj<RegionGeneric>) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            write!(f, "'{}", re.r(s).lifetime.name)
        })
    }

    pub fn ty_generic(&self, ty: Obj<TypeGeneric>) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            f.write_str(ty.r(s).ident.text.text(s.db()))
        })
    }

    pub fn debruijn(&self, debruijn: HrtbDebruijn) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let def = *self.binders.borrow().lookup(debruijn.0);
            self.hrtb_debruijn_name(def).fmt(f)
        })
    }

    pub fn item(&self, item: FnId) -> impl fmt::Display {
        fmt::from_fn(move |f| {
            let s = self.session();
            item.r(s).display_path(s).fmt(f)
        })
    }
}
