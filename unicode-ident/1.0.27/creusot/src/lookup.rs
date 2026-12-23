use crate::tables::{LEAF, TRIE_CONTINUE, TRIE_START};
use creusot_std::prelude::*;

#[logic]
pub(crate) fn start_trie(i: Int) -> Int {
    pearlite! { TRIE_START.0[i]@ }
}

#[logic]
#[requires(0 <= i && i < 511)]
#[ensures(start_trie(i) == TRIE_START.0[i]@)]
pub(crate) fn start_trie_projection(i: Int) {}

#[logic]
pub(crate) fn continue_trie(i: Int) -> Int {
    pearlite! { TRIE_CONTINUE.0[i]@ }
}

#[logic]
#[requires(0 <= i && i < 1793)]
#[ensures(continue_trie(i) == TRIE_CONTINUE.0[i]@)]
pub(crate) fn continue_trie_projection(i: Int) {}

#[logic]
pub(crate) fn leaf_byte(i: Int) -> Int {
    pearlite! { LEAF.0[i]@ }
}

#[logic]
#[requires(0 <= i && i < 8064)]
#[ensures(leaf_byte(i) == LEAF.0[i]@)]
pub(crate) fn leaf_byte_projection(i: Int) {}

#[logic(open(crate))]
pub(crate) fn bit(n: Int, i: Int) -> bool {
    pearlite! { (n / i.pow2()) % 2 != 0 }
}

#[logic(open(crate))]
pub(crate) fn ascii_start(n: Int) -> bool {
    pearlite! { (65 <= n && n <= 90) || (97 <= n && n <= 122) }
}

#[logic(open(crate))]
pub(crate) fn ascii_continue(n: Int) -> bool {
    pearlite! { ascii_start(n) || (48 <= n && n <= 57) || n == 95 }
}

#[logic(open(crate))]
pub(crate) fn start_offset(n: Int) -> Int {
    pearlite! {
        let q = n / 512;
        let i = if q < 511 { q } else { 17 };
        start_trie(i) * 32 + (n / 8) % 64
    }
}

#[logic(open(crate))]
pub(crate) fn continue_offset(n: Int) -> Int {
    pearlite! {
        let q = n / 512;
        let i = if q < 1793 { q } else { 17 };
        3072 + continue_trie(i) * 32 + (n / 8) % 64
    }
}

#[logic(open(crate))]
pub(crate) fn start_lookup(n: Int) -> bool {
    pearlite! {
        if n < 128 { ascii_start(n) } else { bit(leaf_byte(start_offset(n)), n % 8) }
    }
}

#[logic(open(crate))]
pub(crate) fn continue_lookup(n: Int) -> bool {
    pearlite! {
        if n < 128 { ascii_continue(n) } else { bit(leaf_byte(continue_offset(n)), n % 8) }
    }
}

#[path = "certificate_data.rs"]
mod certificate_data;
pub(crate) use certificate_data::*;
