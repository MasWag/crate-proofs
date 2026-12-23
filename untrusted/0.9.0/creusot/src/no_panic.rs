#[allow(unused_imports)]
use creusot_std::prelude::{logic, check, ensures, requires, Seq};
/// A wrapper around a slice that exposes no functions that can panic.
///
/// Intentionally avoids implementing `Debug`, `Eq`, and `PartialEq` to avoid
/// creating a side channel that would leak information about the value.
#[derive(Clone, Copy)]
pub struct Slice<'a> {
    bytes: &'a [u8],
}

impl<'a> Slice<'a> {
    #[logic]
    #[ensures(result.len() <= usize::MAX@)]
    pub(crate) fn data(self) -> Seq<u8> { pearlite! { self.bytes@ } }
}
impl<'a> Slice<'a> {
    #[inline]
    #[check(terminates)]
    #[ensures(result.data() == bytes@)]
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    #[inline]
    #[ensures(match result { Some(b) => i@ < self.data().len() && *b == self.data()[i@], None => i@ >= self.data().len() })]
    pub fn get(&self, i: usize) -> Option<&u8> {
        self.bytes.get(i)
    }

    #[inline]
    #[ensures(match result { Some(s) => r.start@ <= r.end@ && r.end@ <= self.data().len() && s.data() == self.data().subsequence(r.start@, r.end@), None => r.start@ > r.end@ || r.end@ > self.data().len() })]
    pub fn subslice(&self, r: core::ops::Range<usize>) -> Option<Self> {
        self.bytes.get(r).map(|bytes| Self { bytes })
    }

    #[inline]
    #[check(terminates)]
    #[ensures(result == (self.data().len() == 0))]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    #[inline]
    #[check(terminates)]
    #[ensures(result@ == self.data().len())]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    #[check(terminates)]
    #[ensures(result@ == self.data())]
    pub fn as_slice_less_safe(&self) -> &'a [u8] {
        self.bytes
    }
}
