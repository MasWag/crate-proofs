use creusot_std::prelude::*;

#[logic(open(crate))]
pub fn continuation(b: Int) -> bool {
    pearlite! { 128 <= b && b <= 191 }
}

/// Expected width from a legal first byte, zero for every illegal first byte.
#[logic(open(crate))]
pub fn width(b: Int) -> Int {
    pearlite! {
        if 0 <= b && b <= 127 { 1 }
        else if 194 <= b && b <= 223 { 2 }
        else if 224 <= b && b <= 239 { 3 }
        else if 240 <= b && b <= 244 { 4 }
        else { 0 }
    }
}

/// Restrictions on the first continuation exclude overlongs, surrogates and
/// values beyond U+10FFFF. Callers supply a legal multibyte lead.
#[logic(open(crate))]
pub fn second(lead: Int, b: Int) -> bool {
    pearlite! {
        continuation(b) &&
        (lead != 224 || b >= 160) && (lead != 237 || b <= 159) &&
        (lead != 240 || b >= 144) && (lead != 244 || b <= 143)
    }
}

#[logic(open(crate))]
pub fn good(s: Seq<u8>) -> bool {
    pearlite! {
        1 <= s.len() && s.len() == width(s[0]@) &&
        (s.len() < 2 || second(s[0]@, s[1]@)) &&
        (s.len() < 3 || continuation(s[2]@)) &&
        (s.len() < 4 || continuation(s[3]@))
    }
}

/// A nonempty proper prefix of some legal UTF-8 word.
#[logic(open(crate))]
pub fn incomplete(s: Seq<u8>) -> bool {
    pearlite! {
        1 <= s.len() && s.len() < width(s[0]@) &&
        (s.len() < 2 || second(s[0]@, s[1]@)) &&
        (s.len() < 3 || continuation(s[2]@))
    }
}

/// For a word satisfying good, subtracting the fixed tag bits gives the
/// same digits as reducing modulo the width-specific base.
#[logic(open(crate))]
pub fn scalar(s: Seq<u8>) -> Int {
    pearlite! {
        if s.len() == 1 { s[0]@ }
        else if s.len() == 2 { (s[0]@ - 192) * 64 + s[1]@ - 128 }
        else if s.len() == 3 {
            ((s[0]@ - 224) * 64 + s[1]@ - 128) * 64 + s[2]@ - 128
        } else {
            (((s[0]@ - 240) * 64 + s[1]@ - 128) * 64 + s[2]@ - 128) * 64 + s[3]@ - 128
        }
    }
}

#[logic(open(crate))]
pub fn front_step(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) -> bool {
    pearlite! {
        let k = s.len() - rest.len();
        let word = s.subsequence(0, k);
        1 <= k && k <= 4 && k <= s.len() && rest == s.subsequence(k, s.len()) &&
        match item {
            Some(ch) => good(word) && ch@ == scalar(word),
            None => (k == 1 || incomplete(word)) &&
                (s.len() < 1 || !good(s.subsequence(0, 1))) &&
                (s.len() < 2 || !good(s.subsequence(0, 2))) &&
                (s.len() < 3 || !good(s.subsequence(0, 3))) &&
                (s.len() < 4 || !good(s.subsequence(0, 4))) &&
                (s.len() < 2 || k >= 2 || !incomplete(s.subsequence(0, 2))) &&
                (s.len() < 3 || k >= 3 || !incomplete(s.subsequence(0, 3))),
        }
    }
}

#[logic(open(crate))]
pub fn back_step(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) -> bool {
    pearlite! {
        let k = s.len() - rest.len();
        let word = s.subsequence(s.len() - k, s.len());
        1 <= k && k <= 4 && k <= s.len() && rest == s.subsequence(0, s.len() - k) &&
        match item {
            Some(ch) => good(word) && ch@ == scalar(word),
            None => (k == 1 || incomplete(word)) &&
                (s.len() < 1 || !good(s.subsequence(s.len() - 1, s.len()))) &&
                (s.len() < 2 || !good(s.subsequence(s.len() - 2, s.len()))) &&
                (s.len() < 3 || !good(s.subsequence(s.len() - 3, s.len()))) &&
                (s.len() < 4 || !good(s.subsequence(s.len() - 4, s.len()))) &&
                (s.len() < 2 || k >= 2 || !incomplete(s.subsequence(s.len() - 2, s.len()))) &&
                (s.len() < 3 || k >= 3 || !incomplete(s.subsequence(s.len() - 3, s.len()))),
        }
    }
}

#[logic(open(crate))]
pub fn payload(s: Seq<u8>) -> Int {
    pearlite! {
        if s.len() == 1 { s[0]@ }
        else if s.len() == 2 { (s[0]@ % 32) * 64 + s[1]@ % 64 }
        else if s.len() == 3 {
            ((s[0]@ % 16) * 64 + s[1]@ % 64) * 64 + s[2]@ % 64
        } else {
            (((s[0]@ % 8) * 64 + s[1]@ % 64) * 64 + s[2]@ % 64) * 64 + s[3]@ % 64
        }
    }
}

#[cfg(creusot)]
#[logic]
#[requires(good(s))]
#[ensures(scalar(s) == payload(s))]
#[ensures(0 <= payload(s) && payload(s) <= 0x10ffff)]
#[ensures(payload(s) < 0xd800 || 0xdfff < payload(s))]
pub fn scalar_payload(s: Seq<u8>) {
    if s.len() >= 2 {
        proof_assert!(s[1]@ % 64 == s[1]@ - 128);
        if s.len() == 2 {
            proof_assert!(s[0]@ % 32 == s[0]@ - 192);
        } else {
            proof_assert!(s[2]@ % 64 == s[2]@ - 128);
            if s.len() == 3 {
                proof_assert!(s[0]@ % 16 == s[0]@ - 224);
            } else {
                proof_assert!(s[3]@ % 64 == s[3]@ - 128);
                proof_assert!(s[0]@ % 8 == s[0]@ - 240);
            }
        }
    }
}

/// An explicit witness for the legal completion of any incomplete prefix.
#[logic(open(crate))]
pub fn completion(s: Seq<u8>) -> Seq<u8> {
    pearlite! {
        Seq::create(width(s[0]@), |i: Int|
            if i < s.len() { s[i] }
            else if i == 1 && s[0]@ == 224 { 160u8 }
            else if i == 1 && s[0]@ == 240 { 144u8 }
            else { 128u8 })
    }
}

#[logic]
#[requires(incomplete(s))]
#[ensures(s.len() < completion(s).len() && good(completion(s)))]
#[ensures(completion(s).subsequence(0,s.len()) == s)]
pub fn complete_prefix(s: Seq<u8>) {
    proof_assert!(completion(s).subsequence(0, s.len()).ext_eq(s));
}

#[logic]
#[requires(good(word) && 0 < k && k < word.len())]
#[ensures(incomplete(word.subsequence(0,k)))]
pub fn prefix_of_word(word: Seq<u8>, k: Int) {}
