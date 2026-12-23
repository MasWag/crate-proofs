//! Trusted standard-library contracts used by the humantime Creusot profile.
//! Each entry is justified against the pinned toolchain source in ../assumptions.md.
//! These contracts are assumptions about Rust's standard library; they do not verify it.
use creusot_std::prelude::*;

extern_spec! {
    impl char {
        // core/src/char/methods.rs `to_digit`: for radix 10, ASCII '0'..='9' map to 0..=9,
        // every other scalar gives None. Narrowed to radix 10 (the only radix humantime uses).
        #[check(ghost)]
        #[requires(radix@ == 10)]
        #[ensures(match result {
            Some(d) => 48 <= self@ && self@ <= 57 && d@ == self@ - 48,
            None => !(48 <= self@ && self@ <= 57),
        })]
        fn to_digit(self, radix: u32) -> Option<u32>;
    }
}
