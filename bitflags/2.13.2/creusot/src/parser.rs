//! Checked no-std text parsers from the bitflags 2.13.2 text API.
//! The control flow follows the release parser. The standard-library operations
//! absent from the shipped Creusot models have local std-only contracts.

use crate::Flags;
#[cfg(creusot)]
use crate::LawfulBits;
#[cfg(creusot)]
use creusot_std::logic::Set;
use creusot_std::prelude::*;

#[cfg_attr(not(creusot), derive(Debug), allow(dead_code))]
pub struct ParseError(ParseErrorKind);

#[cfg_attr(not(creusot), derive(Debug))]
pub enum ParseErrorKind {
    EmptyFlag,
    InvalidNamedFlag { got: () },
    InvalidHexFlag { got: () },
}

impl ParseError {
    #[logic(open(self))]
    pub fn kind(&self) -> ParseErrorKind {
        self.0
    }

    #[check(terminates)]
    #[ensures(result.kind() == ParseErrorKind::InvalidHexFlag { got: () })]
    pub fn invalid_hex_flag(flag: impl core::fmt::Display) -> Self {
        let _flag = flag;
        let got = {};
        ParseError(ParseErrorKind::InvalidHexFlag { got })
    }

    #[check(terminates)]
    #[ensures(result.kind() == ParseErrorKind::InvalidNamedFlag { got: () })]
    pub fn invalid_named_flag(flag: impl core::fmt::Display) -> Self {
        let _flag = flag;
        let got = {};
        ParseError(ParseErrorKind::InvalidNamedFlag { got })
    }

    #[check(terminates)]
    #[ensures(result.kind() == ParseErrorKind::EmptyFlag)]
    pub const fn empty_flag() -> Self {
        ParseError(ParseErrorKind::EmptyFlag)
    }
}

#[logic(open(self))]
fn whitespace(c: char) -> bool {
    pearlite! {
        (9 <= c@ && c@ <= 13) || c@ == 32 || c@ == 133 || c@ == 160 || c@ == 5760 ||
        (8192 <= c@ && c@ <= 8202) || c@ == 8232 || c@ == 8233 || c@ == 8239 ||
        c@ == 8287 || c@ == 12288
    }
}

#[logic(open(self))]
fn trim_relation(input: Seq<char>, output: Seq<char>) -> bool {
    pearlite! {
        if output.len() == 0 {
            forall<i> 0 <= i && i < input.len() ==> whitespace(input[i])
        } else {
            exists<lo, hi>
               0 <= lo && lo < hi && hi <= input.len() && output == input.subsequence(lo, hi) &&
               !whitespace(input[lo]) && !whitespace(input[hi - 1]) &&
               (forall<i> 0 <= i && i < lo ==> whitespace(input[i])) &&
               (forall<i> hi <= i && i < input.len() ==> whitespace(input[i]))
        }
    }
}

extern_spec! {
    impl str {
        #[check(terminates)]
        #[ensures(trim_relation(self@, result@))]
        fn trim(&self) -> &str;
    }
}

#[logic(open(self))]
fn hex_prefix(input: Seq<char>) -> bool {
    pearlite! {
        input.len() >= 2 && input[0]@ == 48 && input[1]@ == 120
    }
}

// Standard library only. The actual predicate specializes a generic Pattern
// call to the release's two ASCII characters.
#[trusted]
#[check(terminates)]
#[ensures(result == hex_prefix(input@))]
fn std_starts_with_hex(input: &str) -> bool {
    input.starts_with("0x")
}

// This adapter specializes an external generic Pattern call to the release's
// literal lowercase two-character prefix.
#[trusted]
#[check(terminates)]
#[ensures(match result {
    Some(rest) => hex_prefix(input@) && rest@ == input@.subsequence(2, input@.len()),
    None => !hex_prefix(input@),
})]
fn std_strip_hex_prefix(input: &str) -> Option<&str> {
    input.strip_prefix("0x")
}

#[logic(open(self))]
fn hex_digit(c: char, value: Int) -> bool {
    pearlite! {
        (48 <= c@ && c@ <= 57 && value == c@ - 48) ||
        (65 <= c@ && c@ <= 70 && value == c@ - 55) ||
        (97 <= c@ && c@ <= 102 && value == c@ - 87)
    }
}

#[logic(open(self))]
fn u32_hex(input: Seq<char>, value: Int) -> bool {
    pearlite! {
        let start = if input.len() > 0 && input[0]@ == 43 { 1 } else { 0 };
        start < input.len() &&
        0 <= value && value < 4294967296 &&
        (exists<acc: Seq<Int>>
            acc.len() == input.len() - start + 1 && acc[0] == 0 &&
            acc[acc.len() - 1] == value &&
            forall<j> 0 <= j && j < input.len() - start ==>
                exists<digit> hex_digit(input[start + j], digit) &&
                    acc[j + 1] == 16 * acc[j] + digit)
    }
}

// Standard library only. Rust accepts one leading '+', then requires a
// nonempty ASCII digit sequence whose value fits u32.
#[trusted]
#[check(terminates)]
#[ensures(match result {
    Ok(value) => u32_hex(input@, value@),
    Err(_) => forall<value> !u32_hex(input@, value),
})]
fn std_u32_radix16(input: &str) -> Result<u32, core::num::ParseIntError> {
    u32::from_str_radix(input, 16)
}

#[check(terminates)]
#[ensures(match result {
    Ok(value) => u32_hex(input@, value@),
    Err(err) => err.kind() == ParseErrorKind::InvalidHexFlag { got: () } &&
        (forall<value> !u32_hex(input@, value)),
})]
fn parse_hex(input: &str) -> Result<u32, ParseError> {
    match std_u32_radix16(input) {
        Ok(value) => Ok(value),
        Err(_) => Err(ParseError::invalid_hex_flag(input)),
    }
}

mod token {
    use super::*;

    #[cfg(creusot)]
    pub(super) enum TokenObservation {
        Mask(Set<Int>),
        Error(ParseErrorKind),
    }

    #[logic(open(super))]
    pub(super) fn observation<B: Flags>(value: Result<B, ParseError>) -> TokenObservation {
        pearlite! {
            match value {
                Ok(flags) => TokenObservation::Mask(flags.mask()),
                Err(error) => TokenObservation::Error(error.kind()),
            }
        }
    }

    pub(super) trait HexSyntax<B: Flags> {
        #[logic]
        fn hex_result(digits: Seq<char>, outcome: TokenObservation) -> bool;

        #[check(terminates)]
        #[ensures(match result {
            None => !hex_prefix(flag@),
            Some(value) => hex_prefix(flag@) &&
                Self::hex_result(flag@.subsequence(2, flag@.len()), observation(value)),
        })]
        fn prefixed(flag: &str) -> Option<Result<B, ParseError>>;
    }

    pub(super) struct Strict;

    impl<B: Flags> HexSyntax<B> for Strict {
        #[logic(open(super))]
        fn hex_result(_: Seq<char>, outcome: TokenObservation) -> bool {
            pearlite! { outcome == TokenObservation::Error(ParseErrorKind::InvalidHexFlag { got: () }) }
        }

        #[check(terminates)]
        #[ensures(match result {
            None => !hex_prefix(flag@),
            Some(value) => hex_prefix(flag@) &&
                <Self as HexSyntax<B>>::hex_result(flag@.subsequence(2, flag@.len()), observation(value)),
        })]
        fn prefixed(flag: &str) -> Option<Result<B, ParseError>> {
            if std_starts_with_hex(flag) {
                Some(Err(ParseError::invalid_hex_flag(
                    "unsupported hex flag value",
                )))
            } else {
                None
            }
        }
    }

    pub(super) struct Unsigned32;

    impl<B: Flags<Bits = u32>> HexSyntax<B> for Unsigned32 {
        #[logic(open(super))]
        fn hex_result(digits: Seq<char>, outcome: TokenObservation) -> bool {
            pearlite! {
                match outcome {
                    TokenObservation::Mask(mask) => exists<word: u32>
                        u32_hex(digits, word@) && word.mask() == mask,
                    TokenObservation::Error(error) => error == ParseErrorKind::InvalidHexFlag { got: () } &&
                        (forall<value> !u32_hex(digits, value)),
                }
            }
        }

        #[check(terminates)]
        #[ensures(match result {
            None => !hex_prefix(flag@),
            Some(value) => hex_prefix(flag@) &&
                <Self as HexSyntax<B>>::hex_result(flag@.subsequence(2, flag@.len()), observation(value)),
        })]
        fn prefixed(flag: &str) -> Option<Result<B, ParseError>> {
            match std_strip_hex_prefix(flag) {
                None => None,
                Some(suffix) => Some(match parse_hex(suffix) {
                    Ok(word) => Ok(B::from_bits_retain(word)),
                    Err(_) => Err(ParseError::invalid_hex_flag(suffix)),
                }),
            }
        }
    }

    #[logic(open(self))]
    fn token_result<B: Flags, H: HexSyntax<B>>(name: Seq<char>, outcome: TokenObservation) -> bool {
        pearlite! {
            if name.len() == 0 {
                outcome == TokenObservation::Error(ParseErrorKind::EmptyFlag)
            } else if hex_prefix(name) {
                H::hex_result(name.subsequence(2, name.len()), outcome)
            } else {
                let flags = B::FLAGS@;
                match outcome {
                    TokenObservation::Error(kind) => kind == ParseErrorKind::InvalidNamedFlag { got: () } &&
                        (forall<i> 0 <= i && i < flags.len() ==> flags[i].name_model() != name),
                    TokenObservation::Mask(mask) =>
                        exists<i> 0 <= i && i < flags.len() && flags[i].name_model() == name
                            && mask == flags[i].mask_model()
                            && (forall<j> 0 <= j && j < i ==> flags[j].name_model() != name),
                }
            }
        }
    }

    #[logic(open(self))]
    pub(super) fn raw_token_result<B: Flags, H: HexSyntax<B>>(
        raw: Seq<char>,
        outcome: TokenObservation,
    ) -> bool {
        pearlite! {
            exists<name: Seq<char>> trim_relation(raw, name) && token_result::<B, H>(name, outcome)
        }
    }

    // Runtime operations from the parsers' per-token loop body, evaluated
    // in release order. Expand the Option combinator and '?' into an exact match.
    #[check(terminates)]
    #[ensures(raw_token_result::<B, H>(raw@, observation(result)))]
    pub(super) fn parse_token<B: Flags, H: HexSyntax<B>>(raw: &str) -> Result<B, ParseError> {
        let flag = raw.trim();
        proof_assert!(trim_relation(raw@, flag@));

        if flag.is_empty() {
            return Err(ParseError::empty_flag());
        }
        if let Some(result) = H::prefixed(flag) {
            return result;
        }
        match B::from_name(flag) {
            Some(value) => Ok(value),
            None => Err(ParseError::invalid_named_flag(flag)),
        }
    }
}

#[cfg(creusot)]
use token::{observation, raw_token_result, TokenObservation};
use token::{parse_token, HexSyntax, Strict, Unsigned32};

#[logic(open(self))]
fn split_relation(input: Seq<char>, tokens: Seq<Seq<char>>) -> bool {
    pearlite! {
        tokens.len() > 0 &&
        (forall<i, j> 0 <= i && i < tokens.len() && 0 <= j && j < tokens[i].len()
            ==> tokens[i][j] != '|') &&
        tokens.flat_map(|token: Seq<char>| token.push_back('|')).pop_back() == input
    }
}

// The adapter owns only Rust's Split<char> and keeps its exact remaining
// token sequence in the model. The application loop controls all parsing.
struct SplitTokens<'a>(core::str::Split<'a, char>);

#[cfg(creusot)]
impl View for SplitTokens<'_> {
    type ViewTy = Seq<Seq<char>>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

#[trusted]
#[check(terminates)]
#[ensures(split_relation(input@, result@))]
fn std_split(input: &str) -> SplitTokens<'_> {
    SplitTokens(input.split('|'))
}

impl<'a> SplitTokens<'a> {
    #[trusted]
    #[check(terminates)]
    #[ensures(match result {
        None => self@.len() == 0 && (^self)@ == self@,
        Some(token) => self@.len() > 0 && token@ == self@[0] && (^self)@ == self@.tail()
    })]
    fn next(&mut self) -> Option<&'a str> {
        self.0.next()
    }
}

#[logic(open(self))]
fn parsed_prefix<B: Flags, H: HexSyntax<B>>(
    tokens: Seq<Seq<char>>,
    masks: Seq<Set<Int>>,
    acc: Set<Int>,
) -> bool {
    pearlite! {
        masks.len() <= tokens.len() &&
        (forall<i> 0 <= i && i < masks.len() ==>
            raw_token_result::<B, H>(tokens[i], TokenObservation::Mask(masks[i]))) &&
        (forall<bit> acc.contains(bit) ==
            (exists<i> 0 <= i && i < masks.len() && masks[i].contains(bit)))
    }
}

#[logic(open(self))]
fn parse_result<B: Flags, H: HexSyntax<B>>(input: Seq<char>, outcome: TokenObservation) -> bool {
    pearlite! {
        if trim_relation(input, Seq::empty()) {
            outcome == TokenObservation::Mask(Set::empty())
        } else {
            exists<tokens: Seq<Seq<char>>, masks: Seq<Set<Int>>, acc: Set<Int>>
                split_relation(input, tokens) && parsed_prefix::<B, H>(tokens, masks, acc) &&
                match outcome {
                    TokenObservation::Mask(mask) => masks.len() == tokens.len() && mask == acc,
                    TokenObservation::Error(error) => masks.len() < tokens.len() &&
                        raw_token_result::<B, H>(tokens[masks.len()], TokenObservation::Error(error))
                }
        }
    }
}

#[logic(open(self))]
#[ensures(parsed_prefix::<B, H>(tokens, Seq::empty(), Set::empty()))]
fn empty_prefix<B: Flags, H: HexSyntax<B>>(tokens: Seq<Seq<char>>) {}

#[logic(open(self))]
#[requires(0 <= i && i < tokens.len())]
#[ensures(tokens.subsequence(i, tokens.len()).tail() == tokens.subsequence(i + 1, tokens.len()))]
fn suffix_step(tokens: Seq<Seq<char>>, i: Int) {
    proof_assert!(tokens
        .subsequence(i, tokens.len())
        .tail()
        .ext_eq(tokens.subsequence(i + 1, tokens.len())));
}

#[logic(open(self))]
#[requires(parsed_prefix::<B, H>(tokens, masks, acc))]
#[requires(masks.len() < tokens.len())]
#[requires(raw_token_result::<B, H>(tokens[masks.len()], TokenObservation::Mask(chosen)))]
#[ensures(parsed_prefix::<B, H>(tokens, masks.push_back(chosen), acc.union(chosen)))]
fn prefix_step<B: Flags, H: HexSyntax<B>>(
    tokens: Seq<Seq<char>>,
    masks: Seq<Set<Int>>,
    acc: Set<Int>,
    chosen: Set<Int>,
) {
    let extended = masks.push_back(chosen);
    proof_assert!(extended.len() == masks.len() + 1);
    proof_assert!(extended[masks.len()] == chosen);
    proof_assert!(forall<i> 0 <= i && i < masks.len() ==> extended[i] == masks[i]);
    proof_assert!(forall<i> 0 <= i && i < extended.len() ==>
        raw_token_result::<B, H>(tokens[i], TokenObservation::Mask(extended[i])));
    proof_assert!(forall<bit> chosen.contains(bit) ==>
        exists<i> 0 <= i && i < extended.len() && extended[i].contains(bit));
    proof_assert!(forall<bit> (exists<i> 0 <= i && i < masks.len() && masks[i].contains(bit)) ==>
        exists<i> 0 <= i && i < extended.len() && extended[i].contains(bit));
    proof_assert!(forall<bit, i> 0 <= i && i < extended.len() && extended[i].contains(bit) ==>
        chosen.contains(bit) || (0 <= i && i < masks.len() && masks[i].contains(bit)));
}

#[logic(open(self))]
#[requires(split_relation(input, tokens))]
#[requires(!trim_relation(input, Seq::empty()))]
#[requires(parsed_prefix::<B, H>(tokens, masks, acc))]
#[requires(masks.len() == tokens.len())]
#[ensures(parse_result::<B, H>(input, TokenObservation::Mask(acc)))]
fn finished_success<B: Flags, H: HexSyntax<B>>(
    input: Seq<char>,
    tokens: Seq<Seq<char>>,
    masks: Seq<Set<Int>>,
    acc: Set<Int>,
) {
}

#[logic(open(self))]
#[requires(split_relation(input, tokens))]
#[requires(!trim_relation(input, Seq::empty()))]
#[requires(parsed_prefix::<B, H>(tokens, masks, acc))]
#[requires(masks.len() < tokens.len())]
#[requires(raw_token_result::<B, H>(tokens[masks.len()], TokenObservation::Error(error)))]
#[ensures(parse_result::<B, H>(input, TokenObservation::Error(error)))]
fn first_error<B: Flags, H: HexSyntax<B>>(
    input: Seq<char>,
    tokens: Seq<Seq<char>>,
    masks: Seq<Set<Int>>,
    acc: Set<Int>,
    error: ParseErrorKind,
) {
}

#[cfg_attr(not(creusot), allow(unused_assignments, unused_variables))]
#[check(terminates)]
#[ensures(parse_result::<B, H>(input@, observation(result)))]
fn parse_from_str<B: Flags, H: HexSyntax<B>>(input: &str) -> Result<B, ParseError> {
    let mut parsed_flags = B::empty();
    let trimmed = input.trim();
    if trimmed.is_empty() {
        proof_assert!(trim_relation(input@, Seq::empty()));
        return Ok(parsed_flags);
    }
    proof_assert!(!trim_relation(input@, Seq::empty()));

    let mut iter = std_split(input);
    let tokens = snapshot!(iter@);
    let mut masks = snapshot!(Seq::<Set<Int>>::empty());
    proof_assert!(empty_prefix::<B, H>(*tokens) == ());

    #[invariant(split_relation(input@, *tokens))]
    #[invariant(!trim_relation(input@, Seq::empty()))]
    #[invariant(masks.len() <= tokens.len())]
    #[invariant(iter@ == tokens.subsequence(masks.len(), tokens.len()))]
    #[invariant(parsed_prefix::<B, H>(*tokens, *masks, parsed_flags.mask()))]
    #[variant(iter@.len())]
    while let Some(raw) = iter.next() {
        proof_assert!(raw@ == tokens[masks.len()]);
        proof_assert!(suffix_step(*tokens, masks.len()) == ());
        let flag = match parse_token::<B, H>(raw) {
            Ok(value) => value,
            Err(error) => {
                proof_assert!(first_error::<B, H>(input@, *tokens, *masks, parsed_flags.mask(), error.kind()) == ());
                return Err(error);
            }
        };
        let chosen = snapshot!(flag.mask());
        proof_assert!(prefix_step::<B, H>(*tokens, *masks, parsed_flags.mask(), *chosen) == ());
        parsed_flags.insert(flag);
        masks = snapshot!(masks.push_back(*chosen));
    }
    proof_assert!(finished_success::<B, H>(input@, *tokens, *masks, parsed_flags.mask()) == ());
    Ok(parsed_flags)
}

/// Parse exact names, rejecting an empty token or lowercase hexadecimal prefix.
#[check(terminates)]
#[ensures(parse_result::<B, Strict>(input@, observation(result)))]
pub fn from_str_strict<B: Flags>(input: &str) -> Result<B, ParseError> {
    parse_from_str::<B, Strict>(input)
}

/// Parse exact names and unsigned radix-16 tokens, retaining unknown bits.
#[check(terminates)]
#[ensures(parse_result::<B, Unsigned32>(input@, observation(result)))]
pub fn from_str<B: Flags<Bits = u32>>(input: &str) -> Result<B, ParseError> {
    parse_from_str::<B, Unsigned32>(input)
}

#[logic(open(self))]
fn truncated_result<B: Flags<Bits = u32>>(input: Seq<char>, out: TokenObservation) -> bool {
    pearlite! {
        match out {
            TokenObservation::Error(error) => parse_result::<B, Unsigned32>(input, TokenObservation::Error(error)),
            TokenObservation::Mask(mask) => exists<raw: Set<Int>, all: Set<Int>>
                parse_result::<B, Unsigned32>(input, TokenObservation::Mask(raw)) &&
                crate::union_of(B::FLAGS@, B::FLAGS@.len(), false, all) &&
                (forall<i> mask.contains(i) == (raw.contains(i) && all.contains(i))),
        }
    }
}

#[check(terminates)]
#[bitwise_proof]
#[ensures(forall<i> result.mask().contains(i) == (raw.mask().contains(i) && all.mask().contains(i)))]
fn intersection(raw: u32, all: u32) -> u32 {
    raw & all
}

#[check(terminates)]
#[ensures(truncated_result::<B>(input@, observation(result)))]
pub fn from_str_truncate<B: Flags<Bits = u32>>(input: &str) -> Result<B, ParseError> {
    let full = match from_str::<B>(input) {
        Ok(flags) => flags,
        Err(error) => return Err(error),
    };
    let all = B::all().bits();
    let raw = full.bits();
    Ok(B::from_bits_retain(intersection(raw, all)))
}
