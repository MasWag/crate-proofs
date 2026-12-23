//! Verification-only model of `utf8parse::Parser` (specification.md section 3.1).
//!
//! This module is an addition of the Creusot workspace. It contains no runtime code.
use super::types::{Action, State};
use super::Parser;
use crate::utf8_spec::*;
use creusot_std::prelude::*;

/// Forward encoding of a pending sequence (specification.md 3.1 table), as a relation:
/// `encodes(s, st, pt)` holds exactly when `enc(s) == (st, pt)` for a proper prefix `s`.
#[logic(open)]
pub fn encodes(s: Seq<u8>, st: State, pt: Int) -> bool {
    pearlite! {
        if s.len() == 0 { st == State::Ground && pt == 0 }
        else if s.len() == 1 {
            if 0xC2 <= s[0]@ && s[0]@ <= 0xDF { st == State::Tail1 && pt == (s[0]@ - 0xC0) * 64 }
            else if s[0]@ == 0xE0 { st == State::U3_2_e0 && pt == 0 }
            else if s[0]@ == 0xED { st == State::U3_2_ed && pt == 0xD000 }
            else if 0xE1 <= s[0]@ && s[0]@ <= 0xEF { st == State::Tail2 && pt == (s[0]@ - 0xE0) * 4096 }
            else if s[0]@ == 0xF0 { st == State::Utf8_4_3_f0 && pt == 0 }
            else if s[0]@ == 0xF4 { st == State::Utf8_4_3_f4 && pt == 0x100000 }
            else if 0xF1 <= s[0]@ && s[0]@ <= 0xF3 { st == State::Tail3 && pt == (s[0]@ - 0xF0) * 262144 }
            else { false }
        } else if s.len() == 2 {
            if s[0]@ <= 0xEF { st == State::Tail1 && pt == (s[0]@ - 0xE0) * 4096 + (s[1]@ - 0x80) * 64 }
            else { st == State::Tail2 && pt == (s[0]@ - 0xF0) * 262144 + (s[1]@ - 0x80) * 4096 }
        } else if s.len() == 3 {
            st == State::Tail1
                && pt == (s[0]@ - 0xF0) * 262144 + (s[1]@ - 0x80) * 4096 + (s[2]@ - 0x80) * 64
        } else { false }
    }
}

/// `L-ENC-INJ`: the encoding is injective on proper prefixes.
#[logic]
#[requires(proper_prefix(s1) && proper_prefix(s2))]
#[requires(encodes(s1, st, pt) && encodes(s2, st, pt))]
#[ensures(s1 == s2)]
pub fn lemma_enc_inj(s1: Seq<u8>, s2: Seq<u8>, st: State, pt: Int) {
    pearlite! { { let _a = lemma_dec_enc(s1, st, pt); lemma_dec_enc(s2, st, pt) } }
}

/// The encoding is a function of the pending sequence.
#[logic]
#[requires(encodes(s, st1, pt1) && encodes(s, st2, pt2))]
#[ensures(st1 == st2 && pt1 == pt2)]
pub fn lemma_enc_fun(s: Seq<u8>, st1: State, pt1: Int, st2: State, pt2: Int) {}

/// Low nibble as a `u8` literal (logic-only helper of `byte`).
#[logic(open)]
pub fn low_nibble(k: Int) -> u8 {
    pearlite! { if k == 0 { 0u8 } else if k == 1 { 1u8 } else if k == 2 { 2u8 } else if k == 3 { 3u8 } else if k == 4 { 4u8 } else if k == 5 { 5u8 } else if k == 6 { 6u8 } else if k == 7 { 7u8 } else if k == 8 { 8u8 } else if k == 9 { 9u8 } else if k == 10 { 10u8 } else if k == 11 { 11u8 } else if k == 12 { 12u8 } else if k == 13 { 13u8 } else if k == 14 { 14u8 } else { 15u8 } }
}

/// High nibble as a `u8` literal (logic-only helper of `byte`).
#[logic(open)]
pub fn high_nibble(k: Int) -> u8 {
    pearlite! { if k == 0 { 0x00u8 } else if k == 1 { 0x10u8 } else if k == 2 { 0x20u8 } else if k == 3 { 0x30u8 } else if k == 4 { 0x40u8 } else if k == 5 { 0x50u8 } else if k == 6 { 0x60u8 } else if k == 7 { 0x70u8 } else if k == 8 { 0x80u8 } else if k == 9 { 0x90u8 } else if k == 10 { 0xa0u8 } else if k == 11 { 0xb0u8 } else if k == 12 { 0xc0u8 } else if k == 13 { 0xd0u8 } else if k == 14 { 0xe0u8 } else { 0xf0u8 } }
}

/// The `u8` with integer value `n`, built from literals (Pearlite has no `Int as u8`).
#[logic(open)]
#[ensures(0 <= n && n <= 255 ==> result@ == n)]
pub fn byte(n: Int) -> u8 {
    pearlite! { high_nibble(n / 16) + low_nibble(n % 16) }
}

/// Explicit decoding of the field pair into the pending sequence (inverse of `encodes` on
/// proper prefixes, `lemma_dec_enc`).
#[logic(open)]
pub fn dec(st: State, pt: Int) -> Seq<u8> {
    pearlite! {
        match st {
            State::Ground => Seq::empty(),
            State::U3_2_e0 => seq![0xE0u8],
            State::U3_2_ed => seq![0xEDu8],
            State::Utf8_4_3_f0 => seq![0xF0u8],
            State::Utf8_4_3_f4 => seq![0xF4u8],
            State::Tail3 => seq![byte(0xF0 + pt / 262144)],
            State::Tail2 =>
                if pt < 0x10000 { seq![byte(0xE0 + pt / 4096)] }
                else { seq![byte(0xF0 + pt / 262144), byte(0x80 + (pt / 4096) % 64)] },
            State::Tail1 =>
                if pt < 0x800 { seq![byte(0xC0 + pt / 64)] }
                else if pt < 0x10000 { seq![byte(0xE0 + pt / 4096), byte(0x80 + (pt / 64) % 64)] }
                else { seq![byte(0xF0 + pt / 262144), byte(0x80 + (pt / 4096) % 64),
                            byte(0x80 + (pt / 64) % 64)] },
        }
    }
}

/// Decoding inverts the encoding on one-byte proper prefixes.
#[logic]
#[requires(s.len() == 1 && proper_prefix(s) && encodes(s, st, pt))]
#[ensures(dec(st, pt) == s)]
pub fn lemma_dec_enc1(s: Seq<u8>, st: State, pt: Int) {
    pearlite! {
        proof_assert!(dec(st, pt).len() == 1);
        proof_assert!(dec(st, pt)[0]@ == s[0]@);
        proof_assert!(dec(st, pt).ext_eq(s))
    }
}

/// Decoding inverts the encoding on two-byte proper prefixes.
#[logic]
#[requires(s.len() == 2 && proper_prefix(s) && encodes(s, st, pt))]
#[ensures(dec(st, pt) == s)]
pub fn lemma_dec_enc2(s: Seq<u8>, st: State, pt: Int) {
    pearlite! {
        if s[0]@ <= 0xEF {
            proof_assert!(0x800 <= pt && pt < 0x10000);
            proof_assert!(pt / 4096 == s[0]@ - 0xE0);
            proof_assert!(pt / 64 == (s[0]@ - 0xE0) * 64 + (s[1]@ - 0x80));
            proof_assert!((pt / 64) % 64 == s[1]@ - 0x80);
            proof_assert!(dec(st, pt)[0]@ == s[0]@ && dec(st, pt)[1]@ == s[1]@);
            proof_assert!(dec(st, pt).ext_eq(s))
        } else {
            proof_assert!(0x10000 <= pt);
            proof_assert!(pt / 262144 == s[0]@ - 0xF0);
            proof_assert!(pt / 4096 == (s[0]@ - 0xF0) * 64 + (s[1]@ - 0x80));
            proof_assert!((pt / 4096) % 64 == s[1]@ - 0x80);
            proof_assert!(dec(st, pt)[0]@ == s[0]@ && dec(st, pt)[1]@ == s[1]@);
            proof_assert!(dec(st, pt).ext_eq(s))
        }
    }
}

/// Decoding inverts the encoding on three-byte proper prefixes.
#[logic]
#[requires(s.len() == 3 && proper_prefix(s) && encodes(s, st, pt))]
#[ensures(dec(st, pt) == s)]
pub fn lemma_dec_enc3(s: Seq<u8>, st: State, pt: Int) {
    pearlite! {
        proof_assert!(0x10000 <= pt);
        proof_assert!(pt / 262144 == s[0]@ - 0xF0);
        proof_assert!(pt / 4096 == (s[0]@ - 0xF0) * 64 + (s[1]@ - 0x80));
        proof_assert!((pt / 4096) % 64 == s[1]@ - 0x80);
        proof_assert!(pt / 64 == ((s[0]@ - 0xF0) * 64 + (s[1]@ - 0x80)) * 64 + (s[2]@ - 0x80));
        proof_assert!((pt / 64) % 64 == s[2]@ - 0x80);
        proof_assert!(dec(st, pt)[0]@ == s[0]@ && dec(st, pt)[1]@ == s[1]@ && dec(st, pt)[2]@ == s[2]@);
        proof_assert!(dec(st, pt).ext_eq(s))
    }
}

/// Decoding inverts the encoding on proper prefixes.
#[logic]
#[requires(proper_prefix(s) && encodes(s, st, pt))]
#[ensures(dec(st, pt) == s)]
pub fn lemma_dec_enc(s: Seq<u8>, st: State, pt: Int) {
    pearlite! {
        if s.len() == 0 { proof_assert!(dec(st, pt).ext_eq(s)) }
        else if s.len() == 1 { lemma_dec_enc1(s, st, pt) }
        else if s.len() == 2 { lemma_dec_enc2(s, st, pt) }
        else { lemma_dec_enc3(s, st, pt) }
    }
}

/// The pending view: the unique proper prefix whose encoding is the field pair.
impl View for Parser {
    type ViewTy = Seq<u8>;

    // The fields are private to `utf8parse`; the postcondition exports the definition.
    #[logic]
    #[ensures(result == dec(self.state, self.point@))]
    fn view(self) -> Seq<u8> {
        pearlite! { dec(self.state, self.point@) }
    }
}

impl Parser {
    /// `U8P-INV`.
    #[logic]
    #[ensures(result == (proper_prefix(self@) && encodes(self@, self.state, self.point@)))]
    pub fn inv_u8p(self) -> bool {
        pearlite! { proper_prefix(self@) && encodes(self@, self.state, self.point@) }
    }
}

/// Any proper prefix that encodes to the field pair is the view.
#[logic]
#[requires(proper_prefix(s) && encodes(s, p.state, p.point@))]
#[ensures(p.inv_u8p() && p@ == s)]
pub fn lemma_view(p: Parser, s: Seq<u8>) {
    pearlite! { lemma_dec_enc(s, p.state, p.point@) }
}

/// Discriminant of `types::State`.
#[logic(open)]
pub fn disc(st: State) -> Int {
    pearlite! {
        match st {
            State::Ground => 0, State::Tail3 => 1, State::Tail2 => 2, State::Tail1 => 3,
            State::U3_2_e0 => 4, State::U3_2_ed => 5, State::Utf8_4_3_f0 => 6,
            State::Utf8_4_3_f4 => 7,
        }
    }
}

/// Deep model: the pending view on invariant-satisfying values. Values that violate `U8P-INV`
/// are mapped injectively to sequences of length at least 7, which are never proper prefixes.
/// This keeps the derived field-wise equality a refinement of the `PartialEq` trait contract
/// for all values; `lemma_deep_model_view` states that it is the view under `U8P-INV`.
impl DeepModel for Parser {
    type DeepModelTy = Seq<u8>;

    #[logic]
    #[ensures(result == if self.inv_u8p() { self@ }
              else { Seq::create(7 + disc(self.state) + 8 * self.point@, |_i: Int| 0u8) })]
    fn deep_model(self) -> Seq<u8> {
        pearlite! {
            if self.inv_u8p() { self@ }
            else { Seq::create(7 + disc(self.state) + 8 * self.point@, |_i: Int| 0u8) }
        }
    }
}

#[logic]
#[requires(p.inv_u8p())]
#[ensures(p.deep_model() == p@)]
pub fn lemma_deep_model_view(p: Parser) {}

/// Transcription of `types::State::advance` (the implementation table), used as the contract of
/// that private helper. The proof of `Parser::advance` checks it against Table 3-7.
#[logic(open)]
pub fn trans(st: State, b: Int) -> (State, Action) {
    pearlite! {
        match st {
            State::Ground =>
                if b <= 0x7f { (State::Ground, Action::EmitByte) }
                else if 0xc2 <= b && b <= 0xdf { (State::Tail1, Action::SetByte2Top) }
                else if b == 0xe0 { (State::U3_2_e0, Action::SetByte3Top) }
                else if 0xe1 <= b && b <= 0xec { (State::Tail2, Action::SetByte3Top) }
                else if b == 0xed { (State::U3_2_ed, Action::SetByte3Top) }
                else if 0xee <= b && b <= 0xef { (State::Tail2, Action::SetByte3Top) }
                else if b == 0xf0 { (State::Utf8_4_3_f0, Action::SetByte4) }
                else if 0xf1 <= b && b <= 0xf3 { (State::Tail3, Action::SetByte4) }
                else if b == 0xf4 { (State::Utf8_4_3_f4, Action::SetByte4) }
                else { (State::Ground, Action::InvalidSequence) },
            State::U3_2_e0 =>
                if 0xa0 <= b && b <= 0xbf { (State::Tail1, Action::SetByte2) }
                else { (State::Ground, Action::InvalidSequence) },
            State::U3_2_ed =>
                if 0x80 <= b && b <= 0x9f { (State::Tail1, Action::SetByte2) }
                else { (State::Ground, Action::InvalidSequence) },
            State::Utf8_4_3_f0 =>
                if 0x90 <= b && b <= 0xbf { (State::Tail2, Action::SetByte3) }
                else { (State::Ground, Action::InvalidSequence) },
            State::Utf8_4_3_f4 =>
                if 0x80 <= b && b <= 0x8f { (State::Tail2, Action::SetByte3) }
                else { (State::Ground, Action::InvalidSequence) },
            State::Tail3 =>
                if 0x80 <= b && b <= 0xbf { (State::Tail2, Action::SetByte3) }
                else { (State::Ground, Action::InvalidSequence) },
            State::Tail2 =>
                if 0x80 <= b && b <= 0xbf { (State::Tail1, Action::SetByte2) }
                else { (State::Ground, Action::InvalidSequence) },
            State::Tail1 =>
                if 0x80 <= b && b <= 0xbf { (State::Ground, Action::SetByte1) }
                else { (State::Ground, Action::InvalidSequence) },
        }
    }
}

/// Precondition of `perform_action` on the accumulated point.
#[logic(open)]
pub fn action_pre(a: Action, pt: Int, b: Int) -> bool {
    pearlite! {
        match a {
            Action::InvalidSequence => true,
            Action::EmitByte => true,
            Action::SetByte1 => 0 <= pt && pt < 0x200000 && pt % 64 == 0 && is_scalar(pt + b % 64),
            Action::SetByte2 => 0 <= pt && pt < 0x200000 && pt % 4096 == 0,
            Action::SetByte2Top => pt == 0,
            Action::SetByte3 => 0 <= pt && pt < 0x200000 && pt % 262144 == 0,
            Action::SetByte3Top => pt == 0,
            Action::SetByte4 => pt == 0,
        }
    }
}

/// Point after `perform_action`.
#[logic(open)]
pub fn action_point(a: Action, pt: Int, b: Int) -> Int {
    pearlite! {
        match a {
            Action::InvalidSequence => 0,
            Action::EmitByte => pt,
            Action::SetByte1 => 0,
            Action::SetByte2 => pt + (b % 64) * 64,
            Action::SetByte2Top => pt + (b % 32) * 64,
            Action::SetByte3 => pt + (b % 64) * 4096,
            Action::SetByte3Top => pt + (b % 16) * 4096,
            Action::SetByte4 => pt + (b % 8) * 262144,
        }
    }
}

/// One utf8parse step agrees with the Table 3-7 accumulator step.
#[logic]
#[requires(proper_prefix(v) && encodes(v, st, pt))]
#[ensures(action_pre(trans(st, b@).1, pt, b@))]
#[ensures(match trans(st, b@).1 {
    Action::InvalidSequence =>
        u8_outcome(v, b) == AddOutcome::Bad && trans(st, b@).0 == State::Ground,
    Action::EmitByte =>
        u8_outcome(v, b) == AddOutcome::Done(b@) && trans(st, b@).0 == State::Ground && pt == 0,
    Action::SetByte1 =>
        u8_outcome(v, b) == AddOutcome::Done(pt + b@ % 64) && trans(st, b@).0 == State::Ground,
    _ =>
        u8_outcome(v, b) == AddOutcome::More
        && proper_prefix(v.push_back(b))
        && encodes(v.push_back(b), trans(st, b@).0, action_point(trans(st, b@).1, pt, b@)),
})]
pub fn lemma_step(v: Seq<u8>, st: State, pt: Int, b: u8) {}

// Checked consumer statements of the derived `utf8parse::Parser` impls (specification.md 3.4).
// They are verification-only and call the annotated derived bodies.

/// `U8P-DEFAULT`.
#[cfg(creusot)]
#[ensures(result.state == State::Ground && result.point@ == 0)]
#[ensures(result@ == Seq::empty() && result.inv_u8p())]
pub fn u8p_default() -> Parser {
    Parser::default()
}

/// `U8P-CLONE`.
#[cfg(creusot)]
#[ensures(result == *p)]
pub fn u8p_clone(p: &Parser) -> Parser {
    p.clone()
}

/// `U8P-EQ` on values satisfying `U8P-INV` (the trait-level contract of the derived `eq` holds
/// for all values with the deep model above).
#[cfg(creusot)]
#[requires(a.inv_u8p() && b.inv_u8p())]
#[ensures(result == (a@ == b@))]
pub fn u8p_eq(a: &Parser, b: &Parser) -> bool {
    a == b
}
