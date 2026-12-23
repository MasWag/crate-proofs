//! Standard-library contract added by the Creusot workspace (ledgered in assumptions.md).
//!
//! `creusot-std` 0.14.0 has no contract for `core::char::from_u32_unchecked`. The model below
//! restates the `core` safety contract: the argument must be a Unicode scalar value, and the
//! result is the `char` with that value. It does not cover any other function.
use creusot_std::prelude::*;

extern_spec! {
    mod core {
        mod char {
            #[check(terminates)]
            #[requires(i@ <= 0x10FFFF && !(0xD800 <= i@ && i@ <= 0xDFFF))]
            #[ensures(result@ == i@)]
            unsafe fn from_u32_unchecked(i: u32) -> char;
        }
    }

    impl<T: Default> Default for [T; 2] {
        #[ensures(forall<i> 0 <= i && i < 2 ==> T::default.postcondition((), result[i]))]
        fn default() -> [T; 2];
    }

    impl<T: Default> Default for [T; 16] {
        #[ensures(forall<i> 0 <= i && i < 16 ==> T::default.postcondition((), result[i]))]
        fn default() -> [T; 16];
    }

    impl<T: Default> Default for [T; 32] {
        #[ensures(forall<i> 0 <= i && i < 32 ==> T::default.postcondition((), result[i]))]
        fn default() -> [T; 32];
    }
}
