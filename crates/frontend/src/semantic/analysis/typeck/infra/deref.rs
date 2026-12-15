use crate::{
    semantic::{
        infer::{ClauseCx, ClauseFuel, HrtbUniverse, PromiseProbe},
        syntax::{InferTyVarSourceInfo, TraitParam, TraitSpec, Ty, TyKind, TyOrRe},
    },
    utils::salsa::{ListInternExt as _, ValueInternExt as _},
};

pub fn attempt_deref<'db>(ccx: &mut ClauseCx<'db, '_>, curr: Ty<'db>) -> Option<Ty<'db>> {
    let mut fork = ccx.clone().with_probe_mode();

    let res = attempt_deref_clobber_obligations(&mut fork, curr);

    if res.is_some() {
        *ccx = fork;
    }

    res
}

pub fn attempt_deref_clobber_obligations<'db>(
    ccx: &mut ClauseCx<'db, '_>,
    curr: Ty<'db>,
) -> Option<Ty<'db>> {
    let s = ccx.session();
    let lang_items = ccx.lang_items();

    let next_infer_var =
        ccx.fresh_ty_infer_var(HrtbUniverse::ROOT, InferTyVarSourceInfo::DerefHelper);

    let next_infer = TyKind::InferVar(next_infer_var).intern(s);

    // This probing routine works by attempting to resolve an obligation as much as possible and
    // bailing out if an error occurs.
    //
    // Doing this roughly matches `rustc`'s behavior...
    //
    // ```
    // use core::ops::Deref;
    //
    // pub struct Foo;
    //
    // pub struct Bar<T>([T; 0]);
    //
    // impl<T> Bar<T> {
    //     fn bind(&self, _: T) {}
    // }
    //
    // impl<T: Copy> Deref for Bar<T> {
    //     type Target = Foo;
    //
    //     fn deref(&self) -> &Foo {
    //         &Foo
    //     }
    // }
    //
    // // Okay!
    // fn example_1() {
    //     let bar = &Bar::<_>([]);
    //     [&Foo, bar];
    //
    //     bar.bind(3i32);
    // }
    //
    // // No coercion is performed.
    // fn example_2() {
    //     let bar = &Bar::<_>([]);
    //     bar.bind(Vec::new());
    //     [&Foo, bar];
    // }
    //
    // // We complain about `Vec` not being `Copy`.
    // fn example_3() {
    //     let bar = &Bar::<_>([]);
    //     [&Foo, bar];
    //     bar.bind(Vec::new());
    // }
    // ```
    let probe = PromiseProbe::default();

    ccx.oblige_ty_meets_trait_instantiated(
        ClauseFuel::new(),
        HrtbUniverse::ROOT,
        curr,
        TraitSpec {
            def: lang_items.deref_trait().unwrap(),
            params: TraitParam::Equals(TyOrRe::Ty(next_infer)).intern_single(s),
        },
    )
    .probe(probe.clone());

    ccx.poll_obligations();

    if probe.had_error() {
        return None;
    }

    let Ok(resolved) = ccx.lookup_ty_infer_var_after_poll(next_infer_var) else {
        return None;
    };

    Some(resolved)
}
