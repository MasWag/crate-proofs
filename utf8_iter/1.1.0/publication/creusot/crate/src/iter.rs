use creusot_std::prelude::*;

use crate::{edge, spec::*};

#[cfg_attr(not(creusot), derive(Debug, PartialEq, Clone, Copy, Eq, Hash))]
pub struct Utf8CharsError;

#[check(terminates)]
#[ensures(match token {
    Some(ch) => result == ch,
    None => result@ == 0xFFFD,
})]
fn lossy(token: Option<char>) -> char {
    match token {
        Some(ch) => ch,
        None => '\u{FFFD}',
    }
}

#[check(terminates)]
#[ensures(match token {
    Some(ch) => result == Ok(ch),
    None => result == Err(Utf8CharsError),
})]
fn reporting(token: Option<char>) -> Result<char, Utf8CharsError> {
    match token {
        Some(ch) => Ok(ch),
        None => Err(Utf8CharsError),
    }
}

#[logic(open(self))]
fn lossy_output(token: Option<char>, output: char) -> bool {
    pearlite! {
        match token {
            Some(ch) => output == ch,
            None => output@ == 0xFFFD,
        }
    }
}

#[logic(open(self))]
fn reporting_output(token: Option<char>, output: Result<char, Utf8CharsError>) -> bool {
    pearlite! {
        match token {
            Some(ch) => output == Ok(ch),
            None => output == Err(Utf8CharsError),
        }
    }
}

macro_rules! byte_iterator {
    ($name:ident, $output:ty, $convert:ident, $relation:ident) => {
        /// Iterator over the UTF-8 scalar values or malformed maximal subparts.
        pub struct $name<'a> {
            remaining: &'a [u8],
        }

        impl<'a> $name<'a> {
            #[check(terminates)]
            #[ensures(result.remaining@ == bytes@)]
            pub fn new(bytes: &'a [u8]) -> Self {
                Self { remaining: bytes }
            }

            #[check(terminates)]
            #[ensures(result@ == self.remaining@)]
            pub fn as_slice(&self) -> &'a [u8] {
                self.remaining
            }

            #[check(terminates)]
            #[ensures(match result {
                None => self.remaining@.len() == 0 && (^self).remaining@ == self.remaining@,
                Some(output) => exists<token: Option<char>>
                    front_step(self.remaining@, (^self).remaining@, token) && $relation(token, output),
            })]
            pub fn next(&mut self) -> Option<$output> {
                let Some((token, rest)) = edge::front(self.remaining) else {
                    return None;
                };
                self.remaining = rest;
                Some($convert(token))
            }

            #[check(terminates)]
            #[ensures(match result {
                None => self.remaining@.len() == 0 && (^self).remaining@ == self.remaining@,
                Some(output) => exists<token: Option<char>>
                    back_step(self.remaining@, (^self).remaining@, token) && $relation(token, output),
            })]
            pub fn next_back(&mut self) -> Option<$output> {
                let Some((token, rest)) = edge::back(self.remaining) else {
                    return None;
                };
                self.remaining = rest;
                Some($convert(token))
            }

            #[check(terminates)]
            #[ensures(match result {
                None => self.remaining@.len() == 0,
                Some(output) => exists<token: Option<char>, rest: Seq<u8>>
                    back_step(self.remaining@, rest, token) && $relation(token, output),
            })]
            pub fn last(mut self) -> Option<$output> {
                self.next_back()
            }

            #[check(terminates)]
            #[ensures(result@ == crate::partition::token_count(self.remaining@))]
            pub fn count(self) -> usize {
                edge::count(self.remaining)
            }

            #[check(terminates)]
            #[ensures(result.0@ == (self.remaining@.len() + 3) / 4)]
            #[ensures(result.0@ <= crate::partition::token_count(self.remaining@))]
            #[ensures(crate::partition::token_count(self.remaining@) <= self.remaining@.len())]
            #[ensures(match result.1 { Some(n) => n@ == self.remaining@.len(), None => false })]
            pub fn size_hint(&self) -> (usize, Option<usize>) {
                let len = self.remaining.len();
                proof_assert! {
                    crate::partition::count_bounds(self.remaining@);
                    true
                };
                (len / 4 + (len % 4 != 0) as usize, Some(len))
            }
        }

        impl Clone for $name<'_> {
            #[check(terminates)]
            #[ensures(result.remaining@ == self.remaining@)]
            fn clone(&self) -> Self {
                Self { remaining: self.remaining }
            }
        }

        #[cfg(not(creusot))]
        impl Iterator for $name<'_> {
            type Item = $output;

            fn next(&mut self) -> Option<Self::Item> {
                $name::next(self)
            }

            fn last(self) -> Option<Self::Item> {
                $name::last(self)
            }

            fn count(self) -> usize {
                $name::count(self)
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                $name::size_hint(self)
            }
        }

        #[cfg(not(creusot))]
        impl DoubleEndedIterator for $name<'_> {
            fn next_back(&mut self) -> Option<Self::Item> {
                $name::next_back(self)
            }
        }

        #[cfg(not(creusot))]
        impl core::iter::FusedIterator for $name<'_> {}
    };
}

byte_iterator!(Utf8Chars, char, lossy, lossy_output);
byte_iterator!(ErrorReportingUtf8Chars, Result<char, Utf8CharsError>, reporting, reporting_output);

#[cfg(creusot)]
#[logic]
#[requires(0 <= lo && lo <= hi && hi <= original.len())]
#[requires(0 <= start && start <= end && end <= hi - lo)]
#[requires(window == original.subsequence(lo, hi))]
#[requires(rest == window.subsequence(start, end))]
#[ensures(rest == original.subsequence(lo + start, lo + end))]
pub(crate) fn window_slice(
    original: Seq<u8>,
    lo: Int,
    hi: Int,
    start: Int,
    end: Int,
    window: Seq<u8>,
    rest: Seq<u8>,
) {
    proof_assert!(rest.ext_eq(original.subsequence(lo + start, lo + end)));
}

macro_rules! indexed_iterator {
    ($name:ident, $inner:ident, $output:ty, $relation:ident) => {
        /// Iterator over UTF-8 outputs and their original byte positions.
        pub struct $name<'a> {
            front_offset: usize,
            inner: $inner<'a>,
            original: Snapshot<Seq<u8>>,
        }

        impl Invariant for $name<'_> {
            #[logic(open(self))]
            fn invariant(self) -> bool {
                pearlite! {
                    let end = self.front_offset@ + self.inner.remaining@.len();
                    end <= self.original.len() &&
                    self.original.len() <= usize::MAX@ &&
                    self.inner.remaining@ == self.original.subsequence(self.front_offset@, end)
                }
            }
        }

        impl<'a> $name<'a> {
            #[check(terminates)]
            #[ensures(result.front_offset@ == 0 && result.inner.remaining@ == bytes@)]
            #[ensures(*result.original == bytes@)]
            pub fn new(bytes: &'a [u8]) -> Self {
                let _len = bytes.len();
                Self { front_offset: 0, inner: $inner::new(bytes), original: snapshot!(bytes@) }
            }

            #[check(terminates)]
            #[ensures(result@ == self.inner.remaining@)]
            pub fn as_slice(&self) -> &'a [u8] {
                self.inner.as_slice()
            }

            #[check(terminates)]
            #[ensures(result == self.front_offset)]
            pub fn offset(&self) -> usize {
                self.front_offset
            }

            #[check(terminates)]
            #[ensures((^self).original == self.original)]
            #[ensures(match result {
                None => self.inner.remaining@.len() == 0 &&
                    (^self).inner.remaining@ == self.inner.remaining@ &&
                    (^self).front_offset == self.front_offset,
                Some((index, output)) =>
                    index == self.front_offset &&
                    (^self).front_offset@ == self.front_offset@ +
                        self.inner.remaining@.len() - (^self).inner.remaining@.len() &&
                    exists<token: Option<char>> front_step(self.inner.remaining@, (^self).inner.remaining@, token)
                        && $relation(token, output),
            })]
            pub fn next(&mut self) -> Option<(usize, $output)> {
                let pre_len = self.as_slice().len();
                let old_window = snapshot!(self.inner.remaining@);
                match self.inner.next() {
                    None => None,
                    Some(output) => {
                        let index = self.front_offset;
                        let len = self.inner.as_slice().len();
                        proof_assert! {
                            window_slice(*self.original, index@, index@ + pre_len@,
                                pre_len@ - len@, pre_len@, *old_window, self.inner.remaining@);
                            true
                        };
                        self.front_offset += pre_len - len;
                        Some((index, output))
                    }
                }
            }

            #[check(terminates)]
            #[ensures((^self).original == self.original && (^self).front_offset == self.front_offset)]
            #[ensures(match result {
                None => self.inner.remaining@.len() == 0 && (^self).inner.remaining@ == self.inner.remaining@,
                Some((index, output)) =>
                    index@ == self.front_offset@ + (^self).inner.remaining@.len() &&
                    exists<token: Option<char>> back_step(self.inner.remaining@, (^self).inner.remaining@, token)
                        && $relation(token, output),
            })]
            pub fn next_back(&mut self) -> Option<(usize, $output)> {
                let old_window = snapshot!(self.inner.remaining@);
                let Some(output) = self.inner.next_back() else {
                    return None;
                };
                let len = self.inner.as_slice().len();
                proof_assert! {
                    let start = self.front_offset@;
                    window_slice(*self.original, start, start + old_window.len(),
                        0, len@, *old_window, self.inner.remaining@);
                    true
                };
                let index = self.front_offset + len;
                Some((index, output))
            }

            #[check(terminates)]
            #[ensures(match result {
                None => self.inner.remaining@.len() == 0,
                Some((index, output)) => exists<token: Option<char>, rest: Seq<u8>>
                    index@ == self.front_offset@ + rest.len() &&
                    back_step(self.inner.remaining@, rest, token) && $relation(token, output),
            })]
            pub fn last(mut self) -> Option<(usize, $output)> {
                self.next_back()
            }

            #[check(terminates)]
            #[ensures(result@ == crate::partition::token_count(self.inner.remaining@))]
            pub fn count(self) -> usize {
                self.inner.count()
            }

            #[check(terminates)]
            #[ensures(result.0@ == (self.inner.remaining@.len() + 3) / 4)]
            #[ensures(result.0@ <= crate::partition::token_count(self.inner.remaining@))]
            #[ensures(crate::partition::token_count(self.inner.remaining@) <= self.inner.remaining@.len())]
            #[ensures(match result.1 { Some(n) => n@ == self.inner.remaining@.len(), None => false })]
            pub fn size_hint(&self) -> (usize, Option<usize>) {
                self.inner.size_hint()
            }
        }

        impl Clone for $name<'_> {
            #[check(terminates)]
            #[ensures(result.front_offset == self.front_offset)]
            #[ensures(result.inner.remaining@ == self.inner.remaining@)]
            #[ensures(result.original == self.original)]
            fn clone(&self) -> Self {
                Self {
                    front_offset: self.front_offset,
                    inner: self.inner.clone(),
                    original: self.original,
                }
            }
        }

        #[cfg(not(creusot))]
        impl Iterator for $name<'_> {
            type Item = (usize, $output);

            fn next(&mut self) -> Option<Self::Item> {
                $name::next(self)
            }

            fn last(self) -> Option<Self::Item> {
                $name::last(self)
            }

            fn count(self) -> usize {
                $name::count(self)
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                $name::size_hint(self)
            }
        }

        #[cfg(not(creusot))]
        impl DoubleEndedIterator for $name<'_> {
            fn next_back(&mut self) -> Option<Self::Item> {
                $name::next_back(self)
            }
        }

        #[cfg(not(creusot))]
        impl core::iter::FusedIterator for $name<'_> {}
    };
}

indexed_iterator!(Utf8CharIndices, Utf8Chars, char, lossy_output);
indexed_iterator!(ErrorReportingUtf8CharIndices, ErrorReportingUtf8Chars,
    Result<char, Utf8CharsError>, reporting_output);

/// Construct concrete UTF-8 iterators directly from a byte slice.
pub trait Utf8CharsEx {
    fn chars(&self) -> Utf8Chars<'_>;
    fn char_indices(&self) -> Utf8CharIndices<'_>;
}

impl Utf8CharsEx for [u8] {
    #[check(terminates)]
    #[ensures(result.remaining@ == self@)]
    fn chars(&self) -> Utf8Chars<'_> {
        Utf8Chars::new(self)
    }

    #[check(terminates)]
    #[ensures(result.front_offset@ == 0 && result.inner.remaining@ == self@)]
    #[ensures(*result.original == self@)]
    fn char_indices(&self) -> Utf8CharIndices<'_> {
        Utf8CharIndices::new(self)
    }
}
