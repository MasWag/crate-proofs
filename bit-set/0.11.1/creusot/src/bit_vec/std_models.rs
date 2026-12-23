//! Trusted models of standard-library functions that creusot-std 0.14.0 does
//! not specify. Every item is listed in `assumptions.md` (S1-S5).
use super::pop_prefix;
use creusot_std::prelude::*;
use creusot_std::logic::ops::NthBitLogic;

extern_spec! {
    impl u32 {
        // S1: `u32::count_ones` is the population count.
        #[check(ghost)]
        #[ensures(result@ == pop_prefix(self, 32))]
        fn count_ones(self) -> u32;

        // S2: `u32::count_zeros` is `32 - count_ones`.
        #[check(ghost)]
        #[ensures(result@ == 32 - pop_prefix(self, 32))]
        fn count_zeros(self) -> u32;
    }

    impl u8 {
        // S3: `u8::count_ones` / `u8::count_zeros` (only reached through the u8 `BitBlock` impl).
        #[check(ghost)]
        #[ensures(result@ == pop_prefix(self, 8))]
        fn count_ones(self) -> u32;

        #[check(ghost)]
        #[ensures(result@ == 8 - pop_prefix(self, 8))]
        fn count_zeros(self) -> u32;

        // S5: `u8::reverse_bits` reverses the bit order.
        #[check(ghost)]
        #[ensures(forall<k> 0 <= k && k < 8 ==> result.nth_bit(k) == self.nth_bit(7 - k))]
        fn reverse_bits(self) -> u8;
    }

    impl<T, A: core::alloc::Allocator> alloc::vec::Vec<T, A> {
        // S4: `Vec::truncate` keeps the first `min(len, self.len())` elements.
        #[ensures((^self)@ == if len@ < self@.len() { self@.subsequence(0, len@) } else { self@ })]
        fn truncate(&mut self, len: usize);
    }
}
