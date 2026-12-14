use crate::{
    base::Symbol,
    semantic::{
        infer::ClauseCx,
        syntax::{
            AdtInstance, Crate, FnDef, ImplItem, SigAdtInstance, SigTy, SigTyKind, SigTyOrRe,
            SolidTyShape, SolidTyShapeKind, TraitItem, TraitParam, TraitSpec, Ty, TyKind, TyOrRe,
            TyShape,
        },
    },
    utils::{
        lang::{UnionIsectBuilder, UnionIsectIter, UnionIsectOp},
        salsa::{ListIntern, ListInternExt, ValueIntern as _},
    },
};
use balsa::{Obj, Session};
use clay_core::FastHashMap;
use derive_where::derive_where;
use index_vec::{IndexVec, define_index_type};
use salsa::SalsaValue;
use std::slice;

// === ImplCache === //

#[derive(Debug, Default, SalsaValue)]
pub struct ImplCache<'db> {
    by_shape: TyShapeMap<'db, ImplCacheEntry<'db>>,
}

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum ImplCacheEntry<'db> {
    TraitImpl(Obj<'db, ImplItem<'db>>),
    InherentMethod(Obj<'db, FnDef<'db>>),
}

impl<'db> ImplCache<'db> {
    pub fn populate(&mut self, s: &'db Session, krate: Obj<'db, Crate<'db>>) {
        for &item in &**krate.r(s).items {
            let Some(item) = item.r(s).kind.as_impl() else {
                continue;
            };

            let self_ty_shape = SigShapeEraser {
                session: s,
                self_ty: None,
            }
            .shape_of_ty(*item.r(s).target);

            let trait_eraser = SigShapeEraser {
                session: s,
                self_ty: Some(self_ty_shape),
            };

            match *item.r(s).trait_ {
                Some(trait_) => {
                    let arg_count = *trait_.def.r(s).regular_generic_count as usize;

                    self.by_shape.insert(
                        s,
                        trait_eraser.shape_of_trait_impl(
                            trait_.def,
                            &trait_.params.elems.r(s)[..arg_count],
                            *item.r(s).target,
                        ),
                        ImplCacheEntry::TraitImpl(item),
                    );
                }
                None => {
                    for &method in &**item.r(s).methods {
                        let method = method.unwrap();

                        self.by_shape.insert(
                            s,
                            trait_eraser.shape_of_inherent_function(method.r(s).name.text),
                            ImplCacheEntry::InherentMethod(method),
                        );

                        if !*method.r(s).has_self_param {
                            continue;
                        }

                        // We perform an ad-hoc self-type substitution on the receiver to tighten
                        // its bounds. We don't need to bring in a full `ClauseCx` to do this
                        // because entries in the `ImplCache` are only approximations.
                        let receiver = method.r(s).args.r(s)[0].ty;

                        self.by_shape.insert(
                            s,
                            trait_eraser.shape_of_inherent_method(receiver, method.r(s).name.text),
                            ImplCacheEntry::InherentMethod(method),
                        );
                    }
                }
            }
        }
    }

    pub fn gather_inherent_impl_method_candidates<'a>(
        &'a self,
        ccx: &'a ClauseCx<'db, 'a>,
        receiver: Ty<'db>,
        name: Symbol<'db>,
    ) -> impl Iterator<Item = Obj<'db, FnDef<'db>>> + 'a {
        let s = ccx.session();
        let eraser = ImportedShapeEraser { ccx };

        self.by_shape
            .lookup(s, eraser.shape_of_inherent_method(receiver, name))
            .map(|v| {
                let ImplCacheEntry::InherentMethod(v) = *v else {
                    unreachable!()
                };

                v
            })
    }

    pub fn gather_inherent_impl_function_candidates<'a>(
        &'a self,
        ccx: &'_ ClauseCx<'db, '_>,
        self_ty: Ty<'db>,
        name: Symbol<'db>,
    ) -> impl Iterator<Item = Obj<'db, FnDef<'db>>> + use<'db, 'a> {
        let s = ccx.session();
        let eraser = ImportedShapeEraser { ccx };

        self.by_shape
            .lookup(s, eraser.shape_of_inherent_function(self_ty, name))
            .map(|v| {
                let ImplCacheEntry::InherentMethod(v) = *v else {
                    unreachable!()
                };

                v
            })
    }

    pub fn gather_trait_impl_candidates<'a>(
        &'a self,
        ccx: &'a ClauseCx<'db, '_>,
        lhs: Ty<'db>,
        rhs: TraitSpec<'db>,
    ) -> impl Iterator<Item = Obj<'db, ImplItem<'db>>> + 'a {
        let s = ccx.session();
        let eraser = ImportedShapeEraser { ccx };

        self.by_shape
            .lookup(
                s,
                eraser.shape_of_trait_impl(
                    rhs.def,
                    &rhs.params.r(s)[..*rhs.def.r(s).regular_generic_count as usize]
                        .iter()
                        .map(|&v| match v {
                            TraitParam::Equals(v) => v,
                            TraitParam::Unspecified(_) => unreachable!(),
                        })
                        .collect::<Vec<_>>(),
                    lhs,
                ),
            )
            .map(|v| {
                let ImplCacheEntry::TraitImpl(v) = *v else {
                    unreachable!()
                };

                v
            })
    }
}

// === Type Erasure === //

pub struct SigShapeEraser<'db> {
    pub session: &'db Session,
    pub self_ty: Option<TyShape<'db>>,
}

impl<'db> SigShapeEraser<'db> {
    pub fn shape_of_trait_impl(
        &self,
        def: Obj<'db, TraitItem<'db>>,
        args: &[SigTyOrRe<'db>],
        target: SigTy<'db>,
    ) -> TyShape<'db> {
        let s = self.session;

        debug_assert_eq!(args.len(), *def.r(s).regular_generic_count as usize);

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::TraitImpl(def),
            children: [self.shape_of_ty(target)]
                .into_iter()
                .chain(
                    args.iter()
                        .filter_map(|ty| ty.as_ty())
                        .map(|ty| self.shape_of_ty(ty)),
                )
                .intern_iter(s),
        })
    }

    pub fn shape_of_inherent_method(
        &self,
        receiver: SigTy<'db>,
        name: Symbol<'db>,
    ) -> TyShape<'db> {
        let s = self.session;

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentMethodImpl(name),
            children: self.shape_of_ty(receiver).intern_single(s),
        })
    }

    pub fn shape_of_inherent_function(&self, name: Symbol<'db>) -> TyShape<'db> {
        let s = self.session;

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentFunctionImpl(name),
            children: self.self_ty.unwrap().intern_single(s),
        })
    }

    pub fn shape_of_ty(&self, ty: SigTy<'db>) -> TyShape<'db> {
        let s = self.session;

        match ty.r(s).kind {
            SigTyKind::SelfTy => self.self_ty.expect("no self type provided"),

            // It's always safe to be conservative with these types.
            SigTyKind::HrtbVar(_)
            | SigTyKind::Infer
            | SigTyKind::Generic(_)
            | SigTyKind::Alias(_, _)
            | SigTyKind::Project(_)
            | SigTyKind::FnDef(_)
            | SigTyKind::UsedDyn(_)
            | SigTyKind::Trait(_, _, _)
            | SigTyKind::Error(_) => TyShape::Hole,

            SigTyKind::Simple(kind) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Simple(kind),
                children: ListIntern::new_empty(s),
            }),
            SigTyKind::Reference(_re, mutability, pointee) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Reference(mutability),
                children: self.shape_of_ty(pointee).intern_single(s),
            }),
            SigTyKind::Adt(SigAdtInstance { def, params }) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Adt(def),
                children: params
                    .elems
                    .r(s)
                    .iter()
                    .filter_map(|ty| ty.as_ty())
                    .map(|ty| self.shape_of_ty(ty))
                    .intern_iter(s),
            }),
            SigTyKind::Tuple(children) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Tuple(children.r(s).len() as u32),
                children: children
                    .r(s)
                    .iter()
                    .map(|&ty| self.shape_of_ty(ty))
                    .intern_iter(s),
            }),
        }
    }
}

pub struct ImportedShapeEraser<'db, 'a> {
    pub ccx: &'a ClauseCx<'db, 'a>,
}

impl<'db> ImportedShapeEraser<'db, '_> {
    pub fn shape_of_trait_impl(
        &self,
        def: Obj<'db, TraitItem<'db>>,
        args: &[TyOrRe<'db>],
        target: Ty<'db>,
    ) -> TyShape<'db> {
        let s = self.ccx.session();

        debug_assert_eq!(args.len(), *def.r(s).regular_generic_count as usize);

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::TraitImpl(def),
            children: [self.shape_of_ty(target)]
                .into_iter()
                .chain(
                    args.iter()
                        .filter_map(|ty| ty.as_ty())
                        .map(|ty| self.shape_of_ty(ty)),
                )
                .intern_iter(s),
        })
    }

    pub fn shape_of_inherent_method(&self, receiver: Ty<'db>, name: Symbol<'db>) -> TyShape<'db> {
        let s = self.ccx.session();

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentMethodImpl(name),
            children: self.shape_of_ty(receiver).intern_single(s),
        })
    }

    pub fn shape_of_inherent_function(&self, self_ty: Ty<'db>, name: Symbol<'db>) -> TyShape<'db> {
        let s = self.ccx.session();

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentFunctionImpl(name),
            children: self.shape_of_ty(self_ty).intern_single(s),
        })
    }

    pub fn shape_of_ty(&self, ty: Ty<'db>) -> TyShape<'db> {
        let s = self.ccx.session();

        match *self.ccx.peel_ty_infer_var_without_poll(ty).r(s) {
            // It's always safe to be conservative with these types.
            TyKind::HrtbVar(_)
            | TyKind::HrtbProjection(_)
            | TyKind::InferVar(_)
            | TyKind::Universal(_)
            | TyKind::FnDef(_)
            | TyKind::Trait(_, _, _)
            | TyKind::Error(_) => TyShape::Hole,

            TyKind::Simple(kind) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Simple(kind),
                children: ListIntern::new_empty(s),
            }),
            TyKind::Reference(_re, mutability, pointee) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Reference(mutability),
                children: self.shape_of_ty(pointee).intern_single(s),
            }),
            TyKind::Adt(AdtInstance { def, params }) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Adt(def),
                children: params
                    .r(s)
                    .iter()
                    .filter_map(|ty| ty.as_ty())
                    .map(|ty| self.shape_of_ty(ty))
                    .intern_iter(s),
            }),
            TyKind::Tuple(children) => TyShape::Solid(SolidTyShape {
                kind: SolidTyShapeKind::Tuple(children.r(s).len() as u32),
                children: children
                    .r(s)
                    .iter()
                    .map(|&ty| self.shape_of_ty(ty))
                    .intern_iter(s),
            }),
        }
    }
}

// === TyShapeMap === //

#[derive(Debug)]
#[derive_where(Default)]
#[derive(SalsaValue)]
pub struct TyShapeMap<'db, T> {
    #[salsa_value(unsafe(prove(T: SalsaValue)))]
    entries: IndexVec<EntryIdx, T>,
    root_layer: MapLayer<'db>,
}

impl<'db, T> TyShapeMap<'db, T> {
    pub fn insert(&mut self, s: &'db Session, ty: TyShape<'db>, entry: T) {
        let index = self.entries.push(entry);
        self.root_layer.insert(s, ty, index);
    }

    pub fn lookup(&self, s: &'db Session, ty: TyShape<'db>) -> TyShapeMapIter<'_, T> {
        let mut set = UnionIsectBuilder::default();

        self.root_layer.lookup(s, ty, &mut set);

        TyShapeMapIter {
            entries: &self.entries,
            iter: set.finish(),
        }
    }
}

pub struct TyShapeMapIter<'a, T> {
    entries: &'a IndexVec<EntryIdx, T>,
    iter: UnionIsectIter<slice::Iter<'a, EntryIdx>>,
}

impl<'a, T> Iterator for TyShapeMapIter<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<Self::Item> {
        self.iter.next().map(|&v| &self.entries[v])
    }
}

#[derive(Debug, Clone, Default, SalsaValue)]
struct MapLayer<'db> {
    universally_matched_by: Vec<EntryIdx>,
    #[salsa_value(unsafe(prove(
        SolidTyShapeKind<'db>: SalsaValue,
        ConditionalMatcher<'db>: SalsaValue,
    )))]
    conditionally_matched_by: FastHashMap<SolidTyShapeKind<'db>, ConditionalMatcher<'db>>,
}

define_index_type! {
    struct EntryIdx = u32;
}

#[derive(Debug, Clone, SalsaValue)]
enum ConditionalMatcher<'db> {
    Terminal(Vec<EntryIdx>),
    RequiresChildren(Box<[MapLayer<'db>]>),
}

impl<'db> MapLayer<'db> {
    fn insert(&mut self, s: &'db Session, ty: TyShape<'db>, index: EntryIdx) {
        match ty {
            TyShape::Hole => {
                self.universally_matched_by.push(index);
            }
            TyShape::Solid(SolidTyShape { kind, children }) => {
                let child_tys = children.r(s);

                if child_tys.is_empty() {
                    let ConditionalMatcher::Terminal(indices) = self
                        .conditionally_matched_by
                        .entry(kind)
                        .or_insert(ConditionalMatcher::Terminal(Vec::new()))
                    else {
                        unreachable!()
                    };

                    indices.push(index);
                } else {
                    let ConditionalMatcher::RequiresChildren(child_layers) = self
                        .conditionally_matched_by
                        .entry(kind)
                        .or_insert_with(|| {
                            ConditionalMatcher::RequiresChildren(
                                child_tys.iter().map(|_| MapLayer::default()).collect(),
                            )
                        })
                    else {
                        unreachable!()
                    };

                    for (&ty, layer) in child_tys.iter().zip(child_layers) {
                        layer.insert(s, ty, index);
                    }
                }
            }
        }
    }

    fn lookup<'a>(
        &'a self,
        s: &'db Session,
        ty: TyShape<'db>,
        set: &mut UnionIsectBuilder<slice::Iter<'a, EntryIdx>>,
    ) {
        set.push_op(UnionIsectOp::Union);

        if !self.universally_matched_by.is_empty() {
            set.push_iter(self.universally_matched_by.iter());
        }

        if let TyShape::Solid(ty) = ty {
            if let Some(matched_by) = self.conditionally_matched_by.get(&ty.kind) {
                match matched_by {
                    ConditionalMatcher::Terminal(items) => {
                        if !items.is_empty() {
                            set.push_iter(items.iter());
                        }
                    }
                    ConditionalMatcher::RequiresChildren(layers) => {
                        set.push_op(UnionIsectOp::Intersect);
                        for (&ty, layer) in ty.children.r(s).iter().zip(layers) {
                            layer.lookup(s, ty, set);
                        }
                        set.pop_op();
                    }
                }
            }
        } else {
            for matched_by in self.conditionally_matched_by.values() {
                match matched_by {
                    ConditionalMatcher::Terminal(items) => {
                        if !items.is_empty() {
                            set.push_iter(items.iter());
                        }
                    }
                    ConditionalMatcher::RequiresChildren(layers) => {
                        for layer in layers {
                            layer.lookup(s, TyShape::Hole, set);
                        }
                    }
                }
            }
        }

        set.pop_op();
    }
}

// === Tests === //

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic::syntax::SimpleTyKind;
    use balsa::salsa_value_type;
    use clay_core::FastHashSet;
    use salsa::DatabaseImpl;

    #[test]
    fn impl_cache_map() {
        let db = DatabaseImpl::new();
        Session::acquire(&db, salsa_value_type!(()), |s| {
            let mut map = TyShapeMap::<&'static str>::default();

            map.insert(s, TyShape::Hole, "_");
            map.insert(
                s,
                TyShape::Solid(SolidTyShape {
                    kind: SolidTyShapeKind::Tuple(2),
                    children: [
                        TyShape::Hole,
                        TyShape::Solid(SolidTyShape {
                            kind: SolidTyShapeKind::Simple(SimpleTyKind::Bool),
                            children: ListIntern::new_empty(s),
                        }),
                    ]
                    .intern_iter(s),
                }),
                "(_, bool)",
            );
            map.insert(
                s,
                TyShape::Solid(SolidTyShape {
                    kind: SolidTyShapeKind::Tuple(2),
                    children: [
                        TyShape::Solid(SolidTyShape {
                            kind: SolidTyShapeKind::Simple(SimpleTyKind::Str),
                            children: ListIntern::new_empty(s),
                        }),
                        TyShape::Hole,
                    ]
                    .intern_iter(s),
                }),
                "(str, _)",
            );

            assert_eq!(
                map.lookup(
                    s,
                    TyShape::Solid(SolidTyShape {
                        kind: SolidTyShapeKind::Tuple(2),
                        children: [TyShape::Hole, TyShape::Hole].intern_iter(s),
                    }),
                )
                .copied()
                .collect::<FastHashSet<_>>(),
                FastHashSet::from_iter(["_", "(_, bool)", "(str, _)"]),
            );

            assert_eq!(
                map.lookup(
                    s,
                    TyShape::Solid(SolidTyShape {
                        kind: SolidTyShapeKind::Tuple(2),
                        children: [
                            TyShape::Hole,
                            TyShape::Solid(SolidTyShape {
                                kind: SolidTyShapeKind::Simple(SimpleTyKind::Bool),
                                children: ListIntern::new_empty(s)
                            })
                        ]
                        .intern_iter(s),
                    }),
                )
                .copied()
                .collect::<FastHashSet<_>>(),
                FastHashSet::from_iter(["_", "(_, bool)", "(str, _)"]),
            );

            assert_eq!(
                map.lookup(
                    s,
                    TyShape::Solid(SolidTyShape {
                        kind: SolidTyShapeKind::Tuple(2),
                        children: [
                            TyShape::Hole,
                            TyShape::Solid(SolidTyShape {
                                kind: SolidTyShapeKind::Simple(SimpleTyKind::Str),
                                children: ListIntern::new_empty(s)
                            })
                        ]
                        .intern_iter(s),
                    }),
                )
                .copied()
                .collect::<FastHashSet<_>>(),
                FastHashSet::from_iter(["_", "(str, _)"]),
            );
        })
    }
}
