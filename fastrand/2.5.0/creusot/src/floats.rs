//! Integer numerators and supplied word traces for the release float algorithms.
//! Divide each numerator by 2^63 to obtain the corresponding rational value.

use creusot_std::prelude::*;

/// The numerator's common denominator is 2^63.
const ONE: u64 = 0x8000_0000_0000_0000;
const TOP_BIN: u64 = 0x4000_0000_0000_0000;

#[logic(open, inline)]
pub fn rounded_multiple(q: Int, divisor: Int) -> Int {
    let a = q / divisor;
    let b = q % divisor;
    if 2 * b > divisor || 2 * b == divisor && a % 2 == 1 {
        (a + 1) * divisor
    } else {
        a * divisor
    }
}

/// A power-of-two divisor chosen by the bin of q, with no discarded bits for
/// integers that already fit in the format's significand.
#[logic(open)]
pub fn rounding(q: Int, precision: Int, numerator: Int) -> bool {
    pearlite! {
        exists<shift: Int> 0 <= shift && shift <= 63 - precision
            && q < precision.pow2() * shift.pow2()
            && (shift == 0 || (precision - 1).pow2() * shift.pow2() <= q)
            && numerator == rounded_multiple(q, shift.pow2())
    }
}

#[logic(open, inline)]
pub fn threshold(precision: Int) -> Int {
    let exponent = 63;
    exponent.pow2() - (62 - precision).pow2()
}

#[requires(0 < divisor@ && divisor@ <= 0x80_0000_0000)]
#[requires(q@ < ONE@)]
#[requires(q@ / divisor@ < upper@ && upper@ * divisor@ <= ONE@)]
#[ensures(result@ == rounded_multiple(q@, divisor@))]
#[ensures(result@ <= upper@ * divisor@)]
#[ensures(divisor@ <= q@ ==> result@ > 0)]
#[ensures(divisor@ == 1 ==> result == q)]
#[check(terminates)]
fn round(q: u64, divisor: u64, upper: u64) -> u64 {
    let a = q / divisor;
    let b = q % divisor;
    if 2 * b > divisor || 2 * b == divisor && a % 2 == 1 {
        (a + 1) * divisor
    } else {
        a * divisor
    }
}

macro_rules! binary_float {
    ($module:ident, $precision:literal, $significand_limit:literal, $max_shift:literal, $max_divisor:literal) => {
        mod $module {
            use super::*;

            const PRECISION: u32 = $precision;
            const SIG_LIMIT: u64 = $significand_limit;
            const MAX_SHIFT: u32 = $max_shift;
            const MAX_DIVISOR: u64 = $max_divisor;

            // The divisor for the highest bin is handled by the caller so it
            // can prove the exact cutoff for rounding to one.
            #[requires(q < TOP_BIN)]
            #[ensures(0 < result.0@ && result.0@ <= MAX_DIVISOR@ / 2)]
            #[ensures(result.1@ < MAX_SHIFT@ && result.0@ == result.1@.pow2())]
            #[ensures(q@ < SIG_LIMIT@ * result.0@)]
            #[ensures(result.1@ > 0 ==> (SIG_LIMIT@ / 2) * result.0@ <= q@)]
            #[check(terminates)]
            fn scale(q: u64) -> (u64, u32) {
                let mut shift = MAX_SHIFT - 1;
                let mut divisor = MAX_DIVISOR / 2;
                #[invariant(shift@ < MAX_SHIFT@ && divisor@ == shift@.pow2())]
                #[invariant(0 < divisor@ && divisor@ <= MAX_DIVISOR@ / 2)]
                #[invariant(q@ < SIG_LIMIT@ * divisor@)]
                #[variant(shift@)]
                while shift > 0 {
                    if q / divisor >= SIG_LIMIT / 2 {
                        return (divisor, shift);
                    }
                    proof_assert!(divisor@ == 2 * (shift@ - 1).pow2());
                    proof_assert!(q@ < (SIG_LIMIT@ / 2) * divisor@);
                    divisor /= 2;
                    shift -= 1;
                }
                (divisor, shift)
            }

            /// Round half the supplied word to the format's precision.
            #[ensures(rounding(word@ / 2, PRECISION@, result@))]
            #[ensures(result <= ONE)]
            #[ensures((result == ONE) == (word@ / 2 >= threshold(PRECISION@)))]
            #[ensures((result@ == 0) == (word@ == 0 || word@ == 1))]
            #[check(terminates)]
            pub fn inclusive(word: u64) -> u64 {
                let q = word / 2;
                proof_assert!(SIG_LIMIT@ == PRECISION@.pow2());
                proof_assert!(SIG_LIMIT@ / 2 == (PRECISION@ - 1).pow2());
                proof_assert!(MAX_SHIFT@ == 63 - PRECISION@ && MAX_DIVISOR@ == MAX_SHIFT@.pow2());
                if q >= TOP_BIN {
                    let numerator = round(q, MAX_DIVISOR, SIG_LIMIT);
                    proof_assert!((numerator@ == ONE@) == (q@ >= threshold(PRECISION@)));
                    proof_assert!(numerator@ > 0);
                    proof_assert!(q@ < SIG_LIMIT@ * MAX_DIVISOR@);
                    proof_assert!(q@ >= (SIG_LIMIT@ / 2) * MAX_DIVISOR@);
                    numerator
                } else {
                    let (divisor, shift) = scale(q);
                    let numerator = round(q, divisor, SIG_LIMIT);
                    proof_assert!(shift@ > 0 ==> q@ >= divisor@);
                    proof_assert!(shift@ == 0 ==> divisor@ == 1);
                    proof_assert!(numerator@ == 0 ==> q@ == 0);
                    proof_assert!(q@ == 0 ==> numerator@ == 0);
                    numerator
                }
            }

            /// Take the first word whose rounded numerator is below 2^63.
            /// Return the numerator and count of words consumed.
            #[requires(exists<i: Int> 0 <= i && i < words@.len()
                && words@[i]@ / 2 < threshold(PRECISION@))]
            #[ensures(0 < result.1@ && result.1@ <= words@.len())]
            #[ensures(forall<i: Int> 0 <= i && i + 1 < result.1@ ==>
                words@[i]@ / 2 >= threshold(PRECISION@))]
            #[ensures(words@[result.1@ - 1]@ / 2 < threshold(PRECISION@))]
            #[ensures(rounding(words@[result.1@ - 1]@ / 2, PRECISION@, result.0@))]
            #[ensures(result.0 < ONE)]
            #[check(terminates)]
            pub fn exclusive(words: &[u64]) -> (u64, usize) {
                let count = words.len();
                let mut cursor = 0;
                #[invariant(cursor@ < count@ && count@ == words@.len())]
                #[invariant(forall<i: Int> 0 <= i && i < cursor@ ==>
                    words@[i]@ / 2 >= threshold(PRECISION@))]
                #[variant(count@ - cursor@)]
                loop {
                    let numerator = inclusive(words[cursor]);
                    cursor += 1;
                    if numerator < ONE {
                        return (numerator, cursor);
                    }
                }
            }
        }
    };
}

// Precision, 2^precision, 63 - precision, 2^(63 - precision).
binary_float!(binary32, 24, 0x100_0000, 39, 0x80_0000_0000);
binary_float!(binary64, 53, 0x20_0000_0000_0000, 10, 0x400);

pub use binary32::{exclusive as f32, inclusive as f32_inclusive};
pub use binary64::{exclusive as f64, inclusive as f64_inclusive};
