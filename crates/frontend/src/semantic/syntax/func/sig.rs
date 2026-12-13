use crate::{
    base::Span,
    parse::token::Ident,
    semantic::syntax::{
        AdtCtor, AdtCtorFieldIdx, GenericBinder, HirExpr, HirPat, ImplItem, Item, MirBody, SigTy,
        ThirBody, TraitItem, Ty, Visibility,
    },
};
use balsa::{LateInit, Obj, ObjList, ObjPointee, ObjPtrList, Session};
use derive_where::derive_where;
use salsa::SalsaValue;
use std::{
    ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign},
    slice,
};

// === FnItem === //

#[derive(Debug, Clone, SalsaValue)]
pub struct FnItem<'db> {
    pub item: Obj<'db, Item<'db>>,
    pub def: LateInit<Obj<'db, FnDef<'db>>>,
}

balsa::obj_pointee!(FnItem<'db> => [no_eq]);

#[derive(Debug, Clone, SalsaValue)]
pub struct FnDef<'db> {
    pub span: Span<'db>,
    pub owner: LateInit<FnDefOwner<'db>>,
    pub name: Ident<'db>,
    pub impl_vis: Option<Visibility<'db>>,
    pub generics: Obj<'db, GenericBinder<'db>>,
    pub has_self_param: LateInit<bool>,
    pub args: LateInit<ObjList<'db, FnArg<'db>>>,
    pub ret_ty: LateInit<SigTy<'db>>,
    pub hir_body: LateInit<Option<Obj<'db, HirExpr<'db>>>>,
    pub thir_body: LateInit<Option<ThirBody<'db>>>,
    pub mir_body: LateInit<Option<MirBody<'db>>>,
}

balsa::obj_pointee!(FnDef<'db> => [no_eq]);

#[derive(Debug, Copy, Clone, SalsaValue)]
pub enum FnDefOwner<'db> {
    Item(Obj<'db, FnItem<'db>>),
    TraitMethod(Obj<'db, TraitItem<'db>>, u32),
    ImplMethod(Obj<'db, ImplItem<'db>>, u32),
}

impl<'db> FnDefOwner<'db> {
    pub fn as_item(self, s: &'db Session) -> Obj<'db, Item<'db>> {
        match self {
            FnDefOwner::Item(def) => def.r(s).item,
            FnDefOwner::TraitMethod(def, _) => def.r(s).item,
            FnDefOwner::ImplMethod(def, _) => def.r(s).item,
        }
    }
}

#[derive(Debug, Clone, SalsaValue)]
pub struct FnArg<'db> {
    pub span: Span<'db>,
    pub pat: Obj<'db, HirPat<'db>>,
    pub ty: SigTy<'db>,
}

balsa::obj_pointee!(FnArg<'db> => [no_eq]);

// === Divergence === //

#[derive(Debug, Copy, Clone)]
pub enum DivergenceJoin {
    Sequential,
    Choice,
}

impl DivergenceJoin {
    pub fn default_divergence(self) -> Divergence {
        match self {
            DivergenceJoin::Sequential => Divergence::MayDiverge,
            DivergenceJoin::Choice => Divergence::MustDiverge,
        }
    }
}

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq)]
pub enum Divergence {
    MustDiverge,
    MayDiverge,
}

impl Divergence {
    #[must_use]
    pub fn join(self, mode: DivergenceJoin, other: Divergence) -> Divergence {
        match mode {
            DivergenceJoin::Sequential => self & other,
            DivergenceJoin::Choice => self | other,
        }
    }

    pub fn join_assign(&mut self, mode: DivergenceJoin, other: Divergence) {
        *self = self.join(mode, other);
    }
}

impl BitOr for Divergence {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        match (self, rhs) {
            (Divergence::MustDiverge, Divergence::MustDiverge) => Divergence::MustDiverge,
            _ => Divergence::MayDiverge,
        }
    }
}

impl BitOrAssign for Divergence {
    fn bitor_assign(&mut self, rhs: Self) {
        *self = *self | rhs;
    }
}

impl BitAnd for Divergence {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self::Output {
        match (self, rhs) {
            (Divergence::MayDiverge, Divergence::MayDiverge) => Divergence::MayDiverge,
            _ => Divergence::MustDiverge,
        }
    }
}

impl BitAndAssign for Divergence {
    fn bitand_assign(&mut self, rhs: Self) {
        *self = *self & rhs;
    }
}

impl Divergence {
    pub fn must_diverge(self) -> bool {
        matches!(self, Self::MustDiverge)
    }
}

pub type TyAndDivergence<'db> = DivergenceAnd<Ty<'db>>;

#[derive(Debug, Copy, Clone)]
#[must_use]
pub struct DivergenceAnd<T> {
    pub value: T,
    pub divergence: Divergence,
}

impl<T> DivergenceAnd<T> {
    pub const fn new(value: T, divergence: Divergence) -> Self {
        Self { value, divergence }
    }

    pub fn ignore_divergence(self) -> T {
        self.value
    }

    pub fn and_do(self, divergence: &mut Divergence) -> T {
        *divergence &= self.divergence;
        self.value
    }

    pub fn or_do(self, divergence: &mut Divergence) -> T {
        *divergence |= self.divergence;
        self.value
    }

    pub fn join(self, mode: DivergenceJoin, divergence: &mut Divergence) -> T {
        divergence.join_assign(mode, self.divergence);
        self.value
    }
}

// === PatListFrontAndTail === //

#[derive(Debug, SalsaValue)]
#[derive_where(Copy, Clone)]
pub struct PatListFrontAndTail<'db, T: ObjPointee<'db>> {
    pub front: ObjPtrList<'db, T>,
    pub tail: Option<ObjPtrList<'db, T>>,
}

impl<'db, T: ObjPointee<'db>> PatListFrontAndTail<'db, T> {
    pub fn len(self, s: &'db Session) -> PatListFrontAndTailLen {
        if let Some(tail) = self.tail {
            PatListFrontAndTailLen::AtLeast(self.front.r(s).len() as u32 + tail.r(s).len() as u32)
        } else {
            PatListFrontAndTailLen::Exactly(self.front.r(s).len() as u32)
        }
    }

    pub fn all_elems(self, s: &'db Session) -> impl 'db + Iterator<Item = Obj<'db, T>> {
        self.front
            .r(s)
            .iter()
            .chain(self.tail.into_iter().flat_map(|v| v.r(s).iter()))
            .copied()
    }

    pub fn zip<I>(self, iter: I, s: &'db Session) -> PatListFrontAndTailIter<'db, T, I::IntoIter>
    where
        I: IntoIterator<IntoIter: DoubleEndedIterator>,
    {
        PatListFrontAndTailIter {
            front: self.front.r(s).iter(),
            back: match self.tail {
                Some(tail) => tail.r(s).iter(),
                None => [].iter(),
            },
            iter: iter.into_iter(),
        }
    }
}

#[derive(Debug, Copy, Clone)]
pub enum PatListFrontAndTailLen {
    Exactly(u32),
    AtLeast(u32),
}

#[derive(SalsaValue)]
pub struct PatListFrontAndTailIter<'db, T, V>
where
    T: ObjPointee<'db>,
    V: DoubleEndedIterator,
{
    front: slice::Iter<'db, Obj<'db, T>>,
    back: slice::Iter<'db, Obj<'db, T>>,
    iter: V,
}

impl<'db, T, V> ExactSizeIterator for PatListFrontAndTailIter<'db, T, V>
where
    T: ObjPointee<'db>,
    V: DoubleEndedIterator,
{
}

impl<'db, T, V> Iterator for PatListFrontAndTailIter<'db, T, V>
where
    T: ObjPointee<'db>,
    V: DoubleEndedIterator,
{
    type Item = (Obj<'db, T>, V::Item);

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(&front) = self.front.next() {
            return Some((front, self.iter.next().expect("not enough elements")));
        }

        if let Some(&back) = self.back.next_back() {
            return Some((back, self.iter.next_back().expect("not enough elements")));
        }

        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let size = self.front.len() + self.back.len();

        (size, Some(size))
    }
}

// === FieldIdx === //

#[derive(Debug, Copy, Clone, Hash, Eq, PartialEq, SalsaValue)]
pub enum ResolvedFieldIdx<'db> {
    Tuple { field_idx: u32, max_elems: u32 },
    Adt(Obj<'db, AdtCtor<'db>>, AdtCtorFieldIdx),
}
