use creusot_std::prelude::*;

use crate::{edge, spec};

#[logic(open(self))]
fn char_width(c: char) -> Int {
    pearlite! {
        if c@ < 128 { 1 }
        else if c@ < 2048 { 2 }
        else if c@ < 65536 { 3 }
        else { 4 }
    }
}

#[logic(open(self))]
fn lead(c: char) -> Int {
    pearlite! {
        if c@ < 128 { c@ }
        else if c@ < 2048 { 192 + c@ / 64 }
        else if c@ < 65536 { 224 + c@ / 4096 }
        else { 240 + c@ / 262144 }
    }
}

#[logic(open(self))]
fn encoded(word: Seq<u8>, c: char) -> bool {
    pearlite! {
        word.len() == char_width(c) && spec::good(word) &&
        spec::scalar(word) == c@ && word[0]@ == lead(c)
    }
}

extern_spec! {
    impl str {
        #[check(ghost)]
        #[ensures(result@ == self@.to_bytes())]
        #[ensures(self@.len() <= result@.len() && result@.len() <= 4 * self@.len())]
        #[ensures((result@.len() == 0) == (self@.len() == 0))]
        #[ensures(self@.len() > 0 ==> {
            let first = self@[0];
            let last = self@[self@.len() - 1];
            char_width(first) <= result@.len() && char_width(last) <= result@.len() &&
            encoded(result@.subsequence(0, char_width(first)), first) &&
            encoded(result@.subsequence(result@.len() - char_width(last), result@.len()), last) })]
        fn as_bytes(&self) -> &[u8];

        #[check(ghost)]
        #[ensures(self@.len() > 0 && mid@ == char_width(self@[0]) ==>
            match result {
                Some((head, tail)) =>
                    head@.len() == 1 && head@[0] == self@[0] &&
                    tail@ == self@.subsequence(1, self@.len()),
                None => false,
            })]
        #[ensures(self@.len() > 0 &&
            mid@ == self@.to_bytes().len() - char_width(self@[self@.len() - 1]) ==>
            match result {
                Some((head, tail)) =>
                    tail@.len() == 1 && tail@[0] == self@[self@.len() - 1] &&
                    head@ == self@.subsequence(0, self@.len() - 1),
                None => false,
            })]
        #[ensures(match result {
            Some((head, tail)) =>
                mid@ <= self@.to_bytes().len() &&
                head@.to_bytes() == self@.to_bytes().subsequence(0, mid@) &&
                tail@.to_bytes() == self@.to_bytes().subsequence(mid@, self@.to_bytes().len()),
            None => true,
        })]
        fn split_at_checked(&self, mid: usize) -> Option<(&str, &str)>;
    }
}

#[check(terminates)]
#[ensures(match result {
    None => text@.len() == 0,
    Some((ch, rest)) => 0 < text@.len() && text@[0] == ch &&
        rest@ == text@.subsequence(1, text@.len()) &&
        rest@.to_bytes() == text@.to_bytes().subsequence(char_width(ch), text@.to_bytes().len()) &&
        rest@.to_bytes().len() == text@.to_bytes().len() - char_width(ch),
})]
fn first(text: &str) -> Option<(char, &str)> {
    let bytes = text.as_bytes();
    let Some((token, rest)) = edge::front(bytes) else {
        return None;
    };
    proof_assert! {
        crate::partition::front_well_formed(bytes@, rest@, token, text@[0], char_width(text@[0]));
        true
    };
    let ch = token.unwrap();
    let width = bytes.len() - rest.len();
    let (_, tail) = text.split_at_checked(width).unwrap();
    Some((ch, tail))
}

#[check(terminates)]
#[ensures(match result {
    None => text@.len() == 0,
    Some((ch, rest)) => 0 < text@.len() && text@[text@.len() - 1] == ch &&
        rest@ == text@.subsequence(0, text@.len() - 1) &&
        rest@.to_bytes() == text@.to_bytes().subsequence(0, text@.to_bytes().len() - char_width(ch)) &&
        rest@.to_bytes().len() == text@.to_bytes().len() - char_width(ch),
})]
fn last(text: &str) -> Option<(char, &str)> {
    let bytes = text.as_bytes();
    let Some((token, rest)) = edge::back(bytes) else {
        return None;
    };
    proof_assert! {
        let ch = text@[text@.len() - 1];
        crate::partition::back_well_formed(bytes@, rest@, token, ch, char_width(ch));
        token == Some(ch) && bytes@.len() - rest@.len() == char_width(ch)
    };
    let ch = token.unwrap();
    let mid = rest.len();
    let (head, _) = text.split_at_checked(mid).unwrap();
    proof_assert!(head@.to_bytes() == bytes@.subsequence(0, mid@));
    Some((ch, head))
}

/// Scalar-producing specialization of the valid-string traversal.
pub struct StrChars<'a> {
    remaining: &'a str,
}

impl<'a> StrChars<'a> {
    #[check(terminates)]
    #[ensures(result.remaining@ == text@)]
    pub fn new(text: &'a str) -> Self {
        Self { remaining: text }
    }

    #[check(terminates)]
    #[ensures(result@ == self.remaining@)]
    pub fn as_str(&self) -> &'a str {
        self.remaining
    }

    #[check(terminates)]
    #[ensures(match result {
        None => self.remaining@.len() == 0 && (^self).remaining@ == self.remaining@,
        Some(ch) => self.remaining@.len() > 0 && ch == self.remaining@[0] &&
            (^self).remaining@ == self.remaining@.subsequence(1, self.remaining@.len()) &&
            (^self).remaining@.to_bytes() ==
                self.remaining@.to_bytes().subsequence(char_width(ch), self.remaining@.to_bytes().len()) &&
            (^self).remaining@.to_bytes().len() == self.remaining@.to_bytes().len() - char_width(ch),
    })]
    pub fn next(&mut self) -> Option<char> {
        let Some((ch, rest)) = first(self.remaining) else {
            return None;
        };
        self.remaining = rest;
        Some(ch)
    }

    #[check(terminates)]
    #[ensures(match result {
        None => self.remaining@.len() == 0 && (^self).remaining@ == self.remaining@,
        Some(ch) => self.remaining@.len() > 0 && ch == self.remaining@[self.remaining@.len() - 1] &&
            (^self).remaining@ == self.remaining@.subsequence(0, self.remaining@.len() - 1) &&
            (^self).remaining@.to_bytes() ==
                self.remaining@.to_bytes().subsequence(0, self.remaining@.to_bytes().len() - char_width(ch)) &&
            (^self).remaining@.to_bytes().len() == self.remaining@.to_bytes().len() - char_width(ch),
    })]
    pub fn next_back(&mut self) -> Option<char> {
        let Some((ch, rest)) = last(self.remaining) else {
            return None;
        };
        self.remaining = rest;
        Some(ch)
    }

    #[check(terminates)]
    #[ensures(match result {
        None => self.remaining@.len() == 0,
        Some(ch) => self.remaining@.len() > 0 && ch == self.remaining@[self.remaining@.len() - 1],
    })]
    pub fn last(mut self) -> Option<char> {
        self.next_back()
    }

    #[check(terminates)]
    #[ensures(result.0@ == (self.remaining@.to_bytes().len() + 3) / 4)]
    #[ensures(result.0@ <= self.remaining@.len())]
    #[ensures(match result.1 {
        Some(n) => n@ == self.remaining@.to_bytes().len() && self.remaining@.len() <= n@,
        None => false,
    })]
    pub fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.remaining.as_bytes().len();
        (len / 4 + (len % 4 != 0) as usize, Some(len))
    }

    #[check(terminates)]
    #[ensures(result@ == self.remaining@.len())]
    pub fn count(mut self) -> usize {
        let start = snapshot!(self.remaining@.len());
        let _len = self.remaining.as_bytes().len();
        let mut count = 0;
        #[invariant(count@ + self.remaining@.len() == *start)]
        #[invariant(*start <= usize::MAX@)]
        #[variant(self.remaining@.len())]
        loop {
            if let Some(_) = self.next() {
                count += 1;
            } else {
                return count;
            }
        }
    }

    #[check(terminates)]
    #[requires(194 <= bound@ && bound@ <= 244)]
    #[ensures(match result {
        None => (^self).remaining@.len() == 0 &&
            (forall<i: Int> 0 <= i && i < self.remaining@.len() ==> lead(self.remaining@[i]) < bound@),
        Some(ch) => exists<i: Int>
            0 <= i && i < self.remaining@.len() &&
            ch == self.remaining@[i] && lead(ch) >= bound@ &&
            (forall<j: Int> 0 <= j && j < i ==> lead(self.remaining@[j]) < bound@) &&
            (^self).remaining@ == self.remaining@.subsequence(i + 1, self.remaining@.len()),
    })]
    pub fn next_with_minimum_lead(&mut self, bound: u8) -> Option<char> {
        let start = snapshot!(self.remaining@);
        let mut skipped = snapshot!(0int);
        #[invariant(0 <= *skipped && *skipped <= start.len())]
        #[invariant(self.remaining@ == start.subsequence(*skipped, start.len()))]
        #[invariant(forall<i: Int> 0 <= i && i < *skipped ==> lead(start[i]) < bound@)]
        #[variant(self.remaining@.len())]
        loop {
            let before = snapshot!(self.remaining@);
            let bytes = self.remaining.as_bytes();
            if bytes.is_empty() {
                return None;
            }
            let eligible = bytes[0] >= bound;
            let ch = self.next().unwrap();
            proof_assert! {
                advance(*start, *skipped, *before, self.remaining@);
                ch == start[*skipped] && eligible == (lead(ch) >= bound@)
            };
            if eligible {
                return Some(ch);
            }
            skipped = snapshot!(*skipped + 1);
        }
    }
}

impl Clone for StrChars<'_> {
    #[check(terminates)]
    #[ensures(result.remaining@ == self.remaining@)]
    fn clone(&self) -> Self {
        Self {
            remaining: self.remaining,
        }
    }
}

/// Scalar-producing specialization of valid-string traversal with byte indices.
pub struct StrCharIndices<'a> {
    front_offset: usize,
    inner: StrChars<'a>,
    original: Snapshot<Seq<u8>>,
}

impl Invariant for StrCharIndices<'_> {
    #[logic(open(self))]
    fn invariant(self) -> bool {
        pearlite! {
            let bytes = self.inner.remaining@.to_bytes();
            let end = self.front_offset@ + bytes.len();
            end <= self.original.len() && self.original.len() <= usize::MAX@ &&
                bytes == self.original.subsequence(self.front_offset@, end)
        }
    }
}

impl<'a> StrCharIndices<'a> {
    #[check(terminates)]
    #[ensures(result.front_offset@ == 0 && result.inner.remaining@ == text@)]
    #[ensures(*result.original == text@.to_bytes())]
    pub fn new(text: &'a str) -> Self {
        let _len = text.len();
        Self {
            front_offset: 0,
            inner: StrChars::new(text),
            original: snapshot!(text@.to_bytes()),
        }
    }

    #[check(terminates)]
    #[ensures(result@ == self.inner.remaining@)]
    pub fn as_str(&self) -> &'a str {
        self.inner.as_str()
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
        Some((index, ch)) => self.inner.remaining@.len() > 0 &&
            ch == self.inner.remaining@[0] && index == self.front_offset &&
            (^self).front_offset@ == self.front_offset@ + char_width(ch) &&
            (^self).inner.remaining@ ==
                self.inner.remaining@.subsequence(1, self.inner.remaining@.len()),
    })]
    pub fn next(&mut self) -> Option<(usize, char)> {
        let pre_len = self.inner.as_str().len();
        let old_window = snapshot!(self.inner.remaining@.to_bytes());
        let Some(ch) = self.inner.next() else {
            return None;
        };
        let index = self.front_offset;
        let len = self.inner.as_str().len();
        proof_assert! {
            crate::iter::window_slice(*self.original, index@, index@ + pre_len@,
                pre_len@ - len@, pre_len@, *old_window, self.inner.remaining@.to_bytes());
            true
        };
        self.front_offset += pre_len - len;
        Some((index, ch))
    }

    #[check(terminates)]
    #[ensures((^self).original == self.original && (^self).front_offset == self.front_offset)]
    #[ensures(match result {
        None => self.inner.remaining@.len() == 0 && (^self).inner.remaining@ == self.inner.remaining@,
        Some((index, ch)) => self.inner.remaining@.len() > 0 &&
            ch == self.inner.remaining@[self.inner.remaining@.len() - 1] &&
            index@ == self.front_offset@ + (^self).inner.remaining@.to_bytes().len() &&
            (^self).inner.remaining@.to_bytes().len() ==
                self.inner.remaining@.to_bytes().len() - char_width(ch) &&
            (^self).inner.remaining@ ==
                self.inner.remaining@.subsequence(0, self.inner.remaining@.len() - 1),
    })]
    pub fn next_back(&mut self) -> Option<(usize, char)> {
        let old_window = snapshot!(self.inner.remaining@.to_bytes());
        let Some(ch) = self.inner.next_back() else {
            return None;
        };
        let len = self.inner.as_str().len();
        proof_assert! {
            let start = self.front_offset@;
            crate::iter::window_slice(*self.original, start, start + old_window.len(),
                0, len@, *old_window, self.inner.remaining@.to_bytes());
            true
        };
        Some((self.front_offset + len, ch))
    }

    #[check(terminates)]
    #[ensures(match result {
        None => self.inner.remaining@.len() == 0,
        Some((index, ch)) => self.inner.remaining@.len() > 0 &&
            ch == self.inner.remaining@[self.inner.remaining@.len() - 1] &&
            index@ == self.front_offset@ + self.inner.remaining@.to_bytes().len() - char_width(ch),
    })]
    pub fn last(mut self) -> Option<(usize, char)> {
        self.next_back()
    }

    #[check(terminates)]
    #[ensures(result@ == self.inner.remaining@.len())]
    pub fn count(self) -> usize {
        self.inner.count()
    }

    #[check(terminates)]
    #[ensures(result.0@ == (self.inner.remaining@.to_bytes().len() + 3) / 4)]
    #[ensures(result.0@ <= self.inner.remaining@.len())]
    #[ensures(match result.1 {
        Some(n) => n@ == self.inner.remaining@.to_bytes().len() && self.inner.remaining@.len() <= n@,
        None => false,
    })]
    pub fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

impl Clone for StrCharIndices<'_> {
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

#[cfg(creusot)]
#[logic]
#[requires(0 <= n && n < original.len())]
#[requires(prev == original.subsequence(n, original.len()))]
#[requires(rest == prev.subsequence(1, prev.len()))]
#[ensures(rest == original.subsequence(n + 1, original.len()))]
fn advance(original: Seq<char>, n: Int, prev: Seq<char>, rest: Seq<char>) {
    proof_assert!(rest.ext_eq(original.subsequence(n + 1, original.len())));
}
