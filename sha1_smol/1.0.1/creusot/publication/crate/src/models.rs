//! Trusted standard-library models used by the sha1_smol proof (proof build only).
//!
//! Every item here is an `extern_spec!` for a `core` API that creusot-std 0.14.0
//! does not specify. Each one is listed in `../assumptions.md` with its assumed
//! semantics and what it does not guarantee. No application code is trusted.

use crate::spec::rotl;
use core::ops::{Index, IndexMut};
use creusot_std::{prelude::*, std::slice::SliceIndexSpec};

extern_spec! {
    impl u32 {
        // M-ROTL: `rotate_left` is total; its value is `rotl(x, n)` for `0 < n < 32`.
        #[ensures(0u32 < n && n < 32u32 ==> result == rotl(self, n))]
        fn rotate_left(self, n: u32) -> u32;
    }
}

extern_spec! {
    // M-ARRAY-INDEX: `[T; N]: Index<I>` forwards to `[T]: Index<I>` (core's
    // `impl<T, I, const N: usize> Index<I> for [T; N] where [T]: Index<I>`).
    impl<T, I: SliceIndexSpec<[T]>, const N: usize> Index<I> for [T; N] {
        #[requires(ix.in_bounds(self@))]
        #[ensures(ix.has_value(self@, *result))]
        fn index(&self, ix: I) -> &<[T] as Index<I>>::Output;
    }

    // M-ARRAY-INDEX-MUT: the mutable counterpart, writing back in place.
    impl<T, I: SliceIndexSpec<[T]>, const N: usize> IndexMut<I> for [T; N] {
        #[requires(ix.in_bounds(self@))]
        #[ensures(ix.has_value(self@, *result))]
        #[ensures(ix.has_value((^self)@, ^result))]
        #[ensures(ix.resolve_elswhere(self@, (^self)@))]
        fn index_mut(&mut self, ix: I) -> &mut <[T] as Index<I>>::Output;
    }
}
