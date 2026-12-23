//! Verification-only UTF-8 model (specification.md section 2, Unicode Table 3-7).
//!
//! This module is an addition of the Creusot workspace. It contains no runtime code.
use creusot_std::prelude::*;

#[logic(open)]
pub fn is_ascii_byte(b: Int) -> bool {
    pearlite! { 0 <= b && b <= 0x7F }
}

#[logic(open)]
pub fn is_cont(b: Int) -> bool {
    pearlite! { 0x80 <= b && b <= 0xBF }
}

#[logic(open)]
pub fn is_lead(b: Int) -> bool {
    pearlite! { 0xC2 <= b && b <= 0xF4 }
}

/// Sequence length for a byte with `is_ascii_byte` or `is_lead`.
#[logic(open)]
pub fn seq_len(b0: Int) -> Int {
    pearlite! {
        if b0 <= 0x7F { 1 } else if b0 <= 0xDF { 2 } else if b0 <= 0xEF { 3 } else { 4 }
    }
}

#[logic(open)]
pub fn second_lo(b0: Int) -> Int {
    pearlite! { if b0 == 0xE0 { 0xA0 } else if b0 == 0xF0 { 0x90 } else { 0x80 } }
}

#[logic(open)]
pub fn second_hi(b0: Int) -> Int {
    pearlite! { if b0 == 0xED { 0x9F } else if b0 == 0xF4 { 0x8F } else { 0xBF } }
}

/// Byte at position `i >= 1` is acceptable given the lead `s[0]`.
#[logic(open)]
pub fn byte_ok(s: Seq<u8>, i: Int) -> bool {
    pearlite! {
        if i == 1 { second_lo(s[0]@) <= s[1]@ && s[1]@ <= second_hi(s[0]@) }
        else { is_cont(s[i]@) }
    }
}

#[logic(open)]
pub fn well_formed(s: Seq<u8>) -> bool {
    pearlite! {
        s.len() >= 1 &&
        if is_ascii_byte(s[0]@) { s.len() == 1 }
        else { is_lead(s[0]@) && s.len() == seq_len(s[0]@)
               && forall<i> 1 <= i && i < s.len() ==> byte_ok(s, i) }
    }
}

/// Proper prefix of a well-formed sequence. The empty sequence is included.
#[logic(open)]
pub fn proper_prefix(s: Seq<u8>) -> bool {
    pearlite! {
        s.len() == 0 ||
        (is_lead(s[0]@) && s.len() < seq_len(s[0]@)
         && forall<i> 1 <= i && i < s.len() ==> byte_ok(s, i))
    }
}

/// Meaningful when `well_formed(s)`.
#[logic(open)]
pub fn decode(s: Seq<u8>) -> Int {
    pearlite! {
        if s.len() == 1 { s[0]@ }
        else if s.len() == 2 { (s[0]@ - 0xC0) * 64 + (s[1]@ - 0x80) }
        else if s.len() == 3 { (s[0]@ - 0xE0) * 4096 + (s[1]@ - 0x80) * 64 + (s[2]@ - 0x80) }
        else { (s[0]@ - 0xF0) * 262144 + (s[1]@ - 0x80) * 4096
               + (s[2]@ - 0x80) * 64 + (s[3]@ - 0x80) }
    }
}

#[logic(open)]
pub fn is_scalar(n: Int) -> bool {
    pearlite! { 0 <= n && n <= 0x10FFFF && !(0xD800 <= n && n <= 0xDFFF) }
}

/// Code-point row of a well-formed sequence of the given length.
#[logic(open)]
pub fn in_row(len: Int, n: Int) -> bool {
    pearlite! {
        if len == 1 { n <= 0x7F }
        else if len == 2 { 0x80 <= n && n <= 0x7FF }
        else if len == 3 { 0x800 <= n && n <= 0xFFFF }
        else { 0x10000 <= n }
    }
}

/// `L-DECODE-SCALAR`: a well-formed sequence decodes to a scalar value in the code-point row
/// of its length.
#[logic]
#[requires(well_formed(s))]
#[ensures(is_scalar(decode(s)))]
#[ensures(in_row(s.len(), decode(s)))]
pub fn lemma_decode_scalar(s: Seq<u8>) {}

/// Logic-only accumulator outcome (specification.md section 2.3).
pub enum AddOutcome {
    Done(Int),
    More,
    Bad,
}

#[logic(open)]
pub fn u8_outcome(p: Seq<u8>, b: u8) -> AddOutcome {
    pearlite! {
        let q = p.push_back(b);
        if well_formed(q) { AddOutcome::Done(decode(q)) }
        else if proper_prefix(q) { AddOutcome::More }
        else { AddOutcome::Bad }
    }
}

#[logic(open)]
pub fn u8_next(p: Seq<u8>, b: u8) -> Seq<u8> {
    pearlite! {
        match u8_outcome(p, b) { AddOutcome::More => p.push_back(b), _ => Seq::empty() }
    }
}
