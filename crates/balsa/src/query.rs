use derive_where::derive_where;

// === `specify_query!` === //

#[doc(hidden)]
pub mod specify_query_internals {
    pub use super::specify_query;
    pub use crate::Session;
    pub use salsa;
    pub use std::panic;
}

#[macro_export]
macro_rules! specify_query {
    () => {};
    (
        $(#[$($attr:tt)*])*
        $vis:vis fn $name:ident
            $(<$db:lifetime>)? ($id_ty:ty $(,)?) -> $value:ty
            $([ $($salsa_attr:tt)* ])?;

        $($rest:tt)*
    ) => {
        $crate::specify_query! {
            $(#[$($attr)*])*
            $vis fn $name $(<$db>)?($id_ty) -> $value $([$($salsa_attr)*])? {
                $crate::specify_query_internals::panic!("never specified");
            }
        }

        $crate::specify_query! {
            $($rest)*
        }
    };
    (
        $(#[$($attr:tt)*])*
        $vis:vis fn $name:ident
            $(<$db:lifetime>)? ($id_ty:ty $(,)?) -> $value:ty
            $([ $($salsa_attr:tt)* ])?
        {
            $($default:tt)*
        }

        $($rest:tt)*
    ) => {
        $crate::specify_query! {
            $(#[$($attr)*])*
            $vis fn $name $(<$db>)?(s, id: $id_ty) -> $value $([$($salsa_attr)*])? {
                $($default)*
            }
        }

        $crate::specify_query! {
            $($rest)*
        }
    };
    (
        $(#[$($attr:tt)*])*
        $vis:vis fn $name:ident
            $(<$db:lifetime>)? (
                $session:ident,
                $id_name:ident: $id_ty:ty
                $(,)?
            ) -> $value:ty
            $([ $($salsa_attr:tt)* ])?
        {
            $($default:tt)*
        }

        $($rest:tt)*
    ) => {
        #[$crate::specify_query_internals::salsa::tracked(
            specify,
            $($($salsa_attr)*)?
        )]
        $(#[$($attr)*])*
        $vis fn $name $(<$db>)? (
            db: &dyn $crate::specify_query_internals::salsa::Database,
            #[allow(unused)] $id_name: $id_ty,
        ) -> $value {
            $crate::specify_query_internals::Session::acquire(db, |#[allow(unused)] s| {
                $($default)*
            })
        }

        $crate::specify_query! {
            $($rest)*
        }
    };
}

pub use specify_query;

// === `split_query!` === //

pub trait SplitQuery: Sized + 'static {
    type SubmitWrapper: inventory::Collect;
    type FilterFn: 'static + Copy + Send + Sync;
    type InvokeFn: 'static + Copy + Send + Sync;

    fn unwrap_entry(entry: &Self::SubmitWrapper) -> SplitQueryEntry<Self>;
}

#[derive_where(Copy, Clone)]
pub struct SplitQueryEntry<Q: SplitQuery> {
    pub defined_at: &'static str,
    pub filter_func: Q::FilterFn,
    pub invoke_func: Q::InvokeFn,
}

#[track_caller]
pub fn invoke_helper<Q: SplitQuery>(
    mut filter: impl FnMut(SplitQueryEntry<Q>) -> bool,
) -> Q::InvokeFn {
    let mut entries = inventory::iter::<Q::SubmitWrapper>()
        .map(Q::unwrap_entry)
        .filter(|&query| filter(query));

    let Some(first) = entries.next() else {
        let def_locs = inventory::iter::<Q::SubmitWrapper>()
            .map(Q::unwrap_entry)
            .map(|v| v.defined_at)
            .collect::<Vec<_>>();

        if def_locs.is_empty() {
            panic!("query was not implemented");
        } else {
            panic!(
                "no query implementation can handle input: {}",
                def_locs.join(", ")
            );
        }
    };

    if let Some(second) = entries.next() {
        panic!(
            "multiple applicable query implementations: {}",
            [first, second]
                .into_iter()
                .chain(entries)
                .map(|v| v.defined_at)
                .collect::<Vec<&'static str>>()
                .join(", "),
        );
    }

    first.invoke_func
}

#[doc(hidden)]
pub mod split_query_internals {
    pub use super::{SplitQuery, SplitQueryEntry, invoke_helper, split_query};
    pub use inventory::{collect, submit};
    pub use salsa;
    pub use std::primitive::bool;
}

#[macro_export]
macro_rules! split_query {
    (
        $(#[$($query_attr:tt)*])*
        $query_vis:vis tracked $([$($salsa:tt)*])? fn $query_name:ident $(<$($lt:lifetime),* $(,)?>)? (
            $($arg_name:ident: $arg_ty:ty),*
            $(,)?
        ) $(-> $ret:ty)?;

        $($rest:tt)*
    ) => {
        $crate::split_query_internals::split_query! {
            @internal

            #[$crate::split_query_internals::salsa::tracked$(($($salsa)*))?]
            $(#[$($query_attr)*])*
            $query_vis fn $query_name $(<$($lt),*>)? (
                $($arg_name: $arg_ty),*
            ) $(-> $ret)?;
        }

        $crate::split_query_internals::split_query!($($rest)*);
    };
    (
        $(#[$($query_attr:tt)*])*
        $query_vis:vis untracked fn $query_name:ident $(<$($lt:lifetime),* $(,)?>)? (
            $($arg_name:ident: $arg_ty:ty),*
            $(,)?
        ) $(-> $ret:ty)?;

        $($rest:tt)*
    ) => {
        #[allow(unused, non_camel_case_types)]
        $query_vis struct $query_name {
            _priv: !,
        }

        $crate::split_query_internals::split_query! {
            @internal

            $(#[$($query_attr)*])*
            $query_vis fn $query_name $(<$($lt),*>)? (
                $($arg_name: $arg_ty),*
            ) $(-> $ret)?;
        }

        $crate::split_query_internals::split_query!($($rest)*);
    };
    (
        @internal

        $(#[$($query_attr:tt)*])*
        $query_vis:vis fn $query_name:ident $(<$($lt:lifetime),* $(,)?>)? (
            $($arg_name:ident: $arg_ty:ty),*
            $(,)?
        ) $(-> $ret:ty)?;
    ) => {
        $(#[$($query_attr)*])*
        #[allow(unused)]
        $query_vis fn $query_name $(<$($lt),*>)? (
            $($arg_name: $arg_ty),*
        ) $(-> $ret)? {
            $crate::split_query_internals::invoke_helper::<$query_name>(
                |handler| (handler.filter_func)($(&$arg_name,)*),
            )
            ($($arg_name,)*)
        }

        const _: () = {
            $query_vis struct Wrapper(pub $crate::split_query_internals::SplitQueryEntry<$query_name>);

            $crate::split_query_internals::collect!(Wrapper);

            impl $crate::split_query_internals::SplitQuery for $query_name {
                type SubmitWrapper = Wrapper;
                type FilterFn = $(for<$($lt),*>)? fn($(&$arg_ty),*) -> $crate::split_query_internals::bool;
                type InvokeFn = $(for<$($lt),*>)? fn($($arg_ty),*) $(-> $ret)?;

                fn unwrap_entry(entry: &Self::SubmitWrapper) -> $crate::split_query_internals::SplitQueryEntry<Self> {
                    entry.0
                }
            }
        };
    };
    (
        impl $path:ty = fn$(<$db:lifetime>)? (
            $($arg_name:ident: $arg_ty:ty),*
            $(,)?
        ) $(-> $ret:ty)?
        $(
            where (
                $($filter:tt)*
            )
        )?
        {
            $($body:tt)*
        }

        $($rest:tt)*
    ) => {
        #[allow(unused)]
        const _: () = {
            fn invoke $(<$db>)? ( $($arg_name: $arg_ty),* ) $(-> $ret)? {
                $($body)*
            }

            fn filter $(<$db>)? ( $($arg_name: &$arg_ty),* ) -> $crate::split_query_internals::bool {
                $crate::split_query_internals::split_query! {
                    @internal true_or_body
                    $({ $($filter)* })?
                }
            }

            $crate::split_query_internals::submit!(
                type Wrapper = <$path as $crate::split_query_internals::SplitQuery>::SubmitWrapper;

                Wrapper {
                    0: $crate::split_query_internals::SplitQueryEntry::<$path> {
                        defined_at: "meow",
                        filter_func: filter,
                        invoke_func: invoke,
                    }
                }
            );

            $crate::split_query_internals::split_query!($($rest)*);
        };
    };
    (@internal true_or_body) => { true };
    (@internal true_or_body $($body:tt)*) => { $($body)* };
    () => {};
}

pub use split_query;
