//! Trusted standard-library boundary model for `str` byte-range indexing
//! (verification annotation; not release code).
//!
//! `str` is viewed as `Seq<char>` by creusot-std; byte offsets are related to it
//! through `Seq<char>::to_bytes` (UTF-8 encoding). The model states the std
//! semantics of `&s[a..b]`, `&s[..b]` and `&s[a..]`: the call succeeds exactly
//! when the offsets are ordered, within the string and on character
//! boundaries (otherwise std panics), and it returns the characters between
//! those offsets. It says nothing about any other `str` operation.
use creusot_std::prelude::*;
use std::ops::{Index, Range, RangeFrom, RangeTo};
use std::slice::SliceIndex;

/// Byte offset `k` lies on a character boundary of `s` (including `0` and the end).
#[logic(open)]
pub fn boundary(s: Seq<char>, k: Int) -> bool {
    pearlite! { exists<i: Int> 0 <= i && i <= s.len() && s.subsequence(0, i).to_bytes().len() == k }
}

/// `out` is the run of characters of `s` between byte offsets `a` and `b`.
#[logic(open)]
pub fn byte_slice(s: Seq<char>, a: Int, b: Int, out: Seq<char>) -> bool {
    pearlite! {
        exists<i: Int, j: Int> 0 <= i && i <= j && j <= s.len()
            && s.subsequence(0, i).to_bytes().len() == a
            && s.subsequence(0, j).to_bytes().len() == b
            && out == s.subsequence(i, j)
    }
}

pub trait StrIndexSpec: SliceIndex<str> {
    #[logic]
    fn in_bounds(self, s: Seq<char>) -> bool;
    #[logic]
    fn has_value(self, s: Seq<char>, out: Self::Output) -> bool;
}

impl StrIndexSpec for RangeTo<usize> {
    #[logic(open)]
    fn in_bounds(self, s: Seq<char>) -> bool {
        pearlite! { boundary(s, self.end@) }
    }
    #[logic(open)]
    fn has_value(self, s: Seq<char>, out: str) -> bool {
        pearlite! { byte_slice(s, 0, self.end@, out@) }
    }
}

impl StrIndexSpec for Range<usize> {
    #[logic(open)]
    fn in_bounds(self, s: Seq<char>) -> bool {
        pearlite! { self.start@ <= self.end@ && boundary(s, self.start@) && boundary(s, self.end@) }
    }
    #[logic(open)]
    fn has_value(self, s: Seq<char>, out: str) -> bool {
        pearlite! { byte_slice(s, self.start@, self.end@, out@) }
    }
}

impl StrIndexSpec for RangeFrom<usize> {
    #[logic(open)]
    fn in_bounds(self, s: Seq<char>) -> bool {
        pearlite! { boundary(s, self.start@) }
    }
    #[logic(open)]
    fn has_value(self, s: Seq<char>, out: str) -> bool {
        pearlite! { byte_slice(s, self.start@, s.to_bytes().len(), out@) }
    }
}

extern_spec! {
    impl<I: StrIndexSpec> Index<I> for str {
        #[check(ghost)]
        #[requires(ix.in_bounds(self@))]
        #[ensures(ix.has_value(self@, *result))]
        fn index(&self, ix: I) -> &<str as Index<I>>::Output;
    }
}
