use crate::{
    base::Symbol,
    semantic::infer::ClauseCx,
    syntax::{
        defs::{CrateId, FnId, ImplId, TraitId},
        types::{
            AdtInstance, SigAdtInstance, SigTy, SigTyKind, SigTyOrRe, SolidTyShape,
            SolidTyShapeKind, TraitParam, TraitSpec, Ty, TyKind, TyOrRe, TyShape,
        },
    },
    utils::{
        iter::{UnionIsectBuilder, UnionIsectIter, UnionIsectOp},
        salsa::{ListIntern, ListInternExt, ValueIntern as _},
    },
};
use balsa::Session;
use clay_core::FastHashMap;
use derive_where::derive_where;
use index_vec::{IndexVec, define_index_type};
use salsa::Database;
use std::slice;

#[salsa::tracked(no_eq)]
pub fn krate_impl_cache(db: &dyn Database, krate: CrateId) -> ImplCache {
    Session::acquire(db, |s| todo!())
}

// === ImplCache === //

#[derive(Debug, Default)]
pub struct ImplCache {
    by_shape: TyShapeMap<ImplCacheEntry>,
}

#[derive(Debug, Copy, Clone)]
pub enum ImplCacheEntry {
    TraitImpl(ImplId),
    InherentMethod(FnId),
}

impl ImplCache {
    pub fn populate(&mut self, s: &Session, krate: CrateId) {
        for &item in krate.all_def_ids(s.db()).iter() {
            let Ok(item) = item.as_impl(s) else {
                continue;
            };

            let item_sig = item.sig(s);

            let self_ty_shape = SigShapeEraser {
                session: s,
                self_ty: None,
            }
            .shape_of_ty(item_sig.target);

            let trait_eraser = SigShapeEraser {
                session: s,
                self_ty: Some(self_ty_shape),
            };

            match item_sig.trait_ {
                Some(trait_) => {
                    let arg_count = trait_.def.regular_generic_count(s);

                    self.by_shape.insert(
                        s,
                        trait_eraser.shape_of_trait_impl(
                            trait_.def,
                            &trait_.params.elems.r(s)[..arg_count],
                            item_sig.target,
                        ),
                        ImplCacheEntry::TraitImpl(item),
                    );
                }
                None => {
                    for &method in item.methods(s) {
                        let method = method.unwrap();

                        self.by_shape.insert(
                            s,
                            trait_eraser.shape_of_inherent_function(method.name(s).text),
                            ImplCacheEntry::InherentMethod(method),
                        );

                        let method_sig = method.sig(s);

                        if !method_sig.has_self_param {
                            continue;
                        }

                        // We perform an ad-hoc self-type substitution on the receiver to tighten
                        // its bounds. We don't need to bring in a full `ClauseCx` to do this
                        // because entries in the `ImplCache` are only approximations.
                        let receiver = method_sig.inputs[0].ty;

                        self.by_shape.insert(
                            s,
                            trait_eraser.shape_of_inherent_method(receiver, method.name(s).text),
                            ImplCacheEntry::InherentMethod(method),
                        );
                    }
                }
            }
        }
    }

    pub fn gather_inherent_impl_method_candidates<'a, 'sess>(
        &'a self,
        ccx: &'a ClauseCx<'sess>,
        receiver: Ty,
        name: Symbol,
    ) -> impl Iterator<Item = FnId> + 'a {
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
        ccx: &'_ ClauseCx<'a>,
        self_ty: Ty,
        name: Symbol,
    ) -> impl Iterator<Item = FnId> + use<'a> {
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

    pub fn gather_trait_impl_candidates<'a, 'sess>(
        &'a self,
        ccx: &'a ClauseCx<'sess>,
        lhs: Ty,
        rhs: TraitSpec,
    ) -> impl Iterator<Item = ImplId> + 'a {
        let s = ccx.session();
        let eraser = ImportedShapeEraser { ccx };

        self.by_shape
            .lookup(
                s,
                eraser.shape_of_trait_impl(
                    rhs.def,
                    &rhs.params.r(s)[..rhs.def.regular_generic_count(s)]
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

pub struct SigShapeEraser<'a> {
    pub session: &'a Session,
    pub self_ty: Option<TyShape>,
}

impl SigShapeEraser<'_> {
    pub fn shape_of_trait_impl(&self, def: TraitId, args: &[SigTyOrRe], target: SigTy) -> TyShape {
        let s = self.session;

        debug_assert_eq!(args.len(), def.regular_generic_count(s));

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

    pub fn shape_of_inherent_method(&self, receiver: SigTy, name: Symbol) -> TyShape {
        let s = self.session;

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentMethodImpl(name),
            children: self.shape_of_ty(receiver).intern_single(s),
        })
    }

    pub fn shape_of_inherent_function(&self, name: Symbol) -> TyShape {
        let s = self.session;

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentFunctionImpl(name),
            children: self.self_ty.unwrap().intern_single(s),
        })
    }

    pub fn shape_of_ty(&self, ty: SigTy) -> TyShape {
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

pub struct ImportedShapeEraser<'a, 'sess> {
    pub ccx: &'a ClauseCx<'sess>,
}

impl ImportedShapeEraser<'_, '_> {
    pub fn shape_of_trait_impl(&self, def: TraitId, args: &[TyOrRe], target: Ty) -> TyShape {
        let s = self.ccx.session();

        debug_assert_eq!(args.len(), def.regular_generic_count(s));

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

    pub fn shape_of_inherent_method(&self, receiver: Ty, name: Symbol) -> TyShape {
        let s = self.ccx.session();

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentMethodImpl(name),
            children: self.shape_of_ty(receiver).intern_single(s),
        })
    }

    pub fn shape_of_inherent_function(&self, self_ty: Ty, name: Symbol) -> TyShape {
        let s = self.ccx.session();

        TyShape::Solid(SolidTyShape {
            kind: SolidTyShapeKind::InherentFunctionImpl(name),
            children: self.shape_of_ty(self_ty).intern_single(s),
        })
    }

    pub fn shape_of_ty(&self, ty: Ty) -> TyShape {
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
pub struct TyShapeMap<T> {
    entries: IndexVec<EntryIdx, T>,
    root_layer: MapLayer,
}

impl<T> TyShapeMap<T> {
    pub fn insert(&mut self, s: &Session, ty: TyShape, entry: T) {
        let index = self.entries.push(entry);
        self.root_layer.insert(s, ty, index);
    }

    pub fn lookup(&self, s: &Session, ty: TyShape) -> TyShapeMapIter<'_, T> {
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

#[derive(Debug, Clone, Default)]
struct MapLayer {
    universally_matched_by: Vec<EntryIdx>,
    conditionally_matched_by: FastHashMap<SolidTyShapeKind, ConditionalMatcher>,
}

define_index_type! {
    struct EntryIdx = u32;
}

#[derive(Debug, Clone)]
enum ConditionalMatcher {
    Terminal(Vec<EntryIdx>),
    RequiresChildren(Box<[MapLayer]>),
}

impl MapLayer {
    fn insert(&mut self, s: &Session, ty: TyShape, index: EntryIdx) {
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
        s: &Session,
        ty: TyShape,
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
    use crate::syntax::types::SimpleTyKind;
    use clay_core::FastHashSet;
    use salsa::DatabaseImpl;

    #[test]
    fn impl_cache_map() {
        let db = DatabaseImpl::new();
        Session::acquire(&db, |s| {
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
