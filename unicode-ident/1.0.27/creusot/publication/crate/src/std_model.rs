//! Additional standard-library contracts for the methods missing in Creusot 0.14.
use creusot_std::prelude::*;

extern_spec! {
    impl char {
        #[check(terminates)]
        #[ensures(result == (self@ < 128))]
        fn is_ascii(&self) -> bool;
    }

    impl From<char> for u32 {
        #[check(terminates)]
        #[ensures(result@ == value@)]
        fn from(value: char) -> u32;
    }

    impl u8 {
        #[check(terminates)]
        #[requires(rhs@ < 8)]
        #[ensures(result@ == self@ / rhs@.pow2())]
        fn wrapping_shr(self, rhs: u32) -> u8;
    }
}
