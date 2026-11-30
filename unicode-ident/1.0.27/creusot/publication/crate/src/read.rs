#[cfg(creusot)]
use crate::lookup;
use crate::tables::{LEAF, TRIE_CONTINUE, TRIE_START};
use creusot_std::prelude::*;

#[inline]
#[check(terminates)]
#[requires(index@ < 511)]
#[ensures(result@ == lookup::start_trie(index@))]
pub(crate) fn start(index: usize) -> u8 {
    let byte = TRIE_START.0[index];
    proof_assert! {
        lookup::start_trie_projection(index@);
        byte@ == lookup::start_trie(index@)
    };
    byte
}

#[inline]
#[check(terminates)]
#[requires(index@ < 1793)]
#[ensures(result@ == lookup::continue_trie(index@))]
pub(crate) fn continuation(index: usize) -> u8 {
    let byte = TRIE_CONTINUE.0[index];
    proof_assert! {
        lookup::continue_trie_projection(index@);
        byte@ == lookup::continue_trie(index@)
    };
    byte
}

#[inline]
#[check(terminates)]
#[requires(index@ < 8064)]
#[ensures(result@ == lookup::leaf_byte(index@))]
pub(crate) fn leaf(index: usize) -> u8 {
    let byte = LEAF.0[index];
    proof_assert! {
        lookup::leaf_byte_projection(index@);
        byte@ == lookup::leaf_byte(index@)
    };
    byte
}
