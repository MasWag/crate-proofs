// Copyright 2012-2014 The Rust Project Developers and Eric Kidd.  See the
// COPYRIGHT-RUST.txt file at the top-level directory of this distribution.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed except
// according to those terms.


//! A simple library implementing the [CESU-8 compatibility encoding
//! scheme](http://www.unicode.org/reports/tr26/tr26-2.html).  This is a
//! non-standard variant of UTF-8 that is used internally by some systems
//! that need to represent UTF-16 data as 8-bit characters.  Yes, this is
//! ugly.
//!
//! Use of this encoding is discouraged by the Unicode Consortium.  It's OK
//! for working with existing internal APIs, but it should not be used for
//! transmitting or storing data.
//!
//! ```
//! use std::borrow::Cow;
//! use cesu8::{from_cesu8, to_cesu8};
//!
//! // 16-bit Unicode characters are the same in UTF-8 and CESU-8.
//! assert_eq!(Cow::Borrowed("aé日".as_bytes()),
//!            to_cesu8("aé日"));
//! assert_eq!(Cow::Borrowed("aé日"),
//!            from_cesu8("aé日".as_bytes()).unwrap());
//!
//! // This string is CESU-8 data containing a 6-byte surrogate pair,
//! // which decodes to a 4-byte UTF-8 string.
//! let data = &[0xED, 0xA0, 0x81, 0xED, 0xB0, 0x81];
//! assert_eq!(Cow::Borrowed("\u{10401}"),
//!            from_cesu8(data).unwrap());
//! ```
//!
//! ### A note about security
//!
//! As a general rule, this library is intended to fail on malformed or
//! unexpected input.  CESU-8 is supposed to be an internal-only format,
//! and if we're seeing malformed data, we assume that it's either a bug in
//! somebody's code, or an attacker is trying to improperly encode data to
//! evade security checks.
//!
//! If you have a use case for lossy conversion to UTF-8, or conversion
//! from mixed UTF-8/CESU-8 data, please feel free to submit a pull request
//! for `from_cesu8_lossy_permissive` with appropriate behavior.
//!
//! ### Java and U+0000, and other variants
//!
//! Java uses the CESU-8 encoding as described above, but with one
//! difference: The null character U+0000 is represented as an overlong
//! UTF-8 sequence `C0 80`. This is supported by the `from_java_cesu8` and
//! `to_java_cesu8` methods.
//!
//! ### Surrogate pairs and UTF-8
//!
//! The UTF-16 encoding uses "surrogate pairs" to represent Unicode code
//! points in the range from U+10000 to U+10FFFF.  These are 16-bit numbers
//! in the range 0xD800 to 0xDFFF.
//!
//! * 0xD800 to 0xDBFF: First half of surrogate pair.  When encoded as
//!   CESU-8, these become **1110**1101 **10**100000 **10**000000 to
//!   **1110**1101 **10**101111 **10**111111.
//!
//! * 0xDC00 to 0xDFFF: Second half of surrogate pair.  These become
//!   **1110**1101 **10**110000 **10**000000 to
//!   **1110**1101 **10**111111 **10**111111.
//!
//! Wikipedia [explains](http://en.wikipedia.org/wiki/UTF-16) the
//! code point to UTF-16 conversion process:
//!
//! > Consider the encoding of U+10437 (𐐷):
//! >
//! > * Subtract 0x10000 from 0x10437. The result is 0x00437, 0000 0000 0100
//! >   0011 0111.
//! > * Split this into the high 10-bit value and the low 10-bit value:
//! >   0000000001 and 0000110111.
//! > * Add 0xD800 to the high value to form the high surrogate: 0xD800 +
//! >   0x0001 = 0xD801.
//! > * Add 0xDC00 to the low value to form the low surrogate: 0xDC00 +
//! >   0x0037 = 0xDC37.

#![warn(missing_docs)]

extern crate core;
extern crate creusot_std;

use creusot_std::prelude::{bitwise_proof, ensures, invariant, ghost, logic, pearlite, proof_assert, requires, snapshot, Int, Seq, Snapshot, View};


use creusot_std::std::char::CharExt;
use std::borrow::Cow;
use std::error::Error;
use std::fmt;
use std::result::Result;
use std::slice;
use std::str::from_utf8;
use unicode::utf8_char_width;

mod unicode;
mod decoder_specs;
#[cfg(creusot)]
#[cfg(creusot)]
mod decoder_lemmas;
mod encode_model;
#[cfg(creusot)]
mod round_trip;

/// Mask of the value bits of a continuation byte.
const CONT_MASK: u8 = 0b0011_1111u8;
/// Value of the tag bits (tag mask is !CONT_MASK) of a continuation byte.
const TAG_CONT_U8: u8 = 0b1000_0000u8;

/// The CESU-8 data could not be decoded as valid UTF-8 data.
#[derive(Clone, Copy, Debug)]
pub struct Cesu8DecodingError;

impl Error for Cesu8DecodingError {
    fn description(&self) -> &str { "decoding error" }
    fn cause(&self) -> Option<&Error> { None }
}

impl fmt::Display for Cesu8DecodingError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "could not convert CESU-8 data to UTF-8")
    }
}

/// Which variant of the encoding are we working with?
#[derive(creusot_std::prelude::PartialEq, Eq, creusot_std::prelude::DeepModel)]
enum Variant {
    /// Regular CESU-8, with '\0' represented by itself.
    Standard,
    /// This is technically Java's "Modified UTF-8", which is supposedly
    /// like CESU-8, except that it UTF-8 encodes the '\0' byte.  I'm sure
    /// it seemed like a good idea at the time.
    Java,
}

/// Convert CESU-8 data to a Rust string, re-encoding only if necessary.
/// Returns an error if the data cannot be represented as valid UTF-8.
///
/// ```
/// use std::borrow::Cow;
/// use cesu8::from_cesu8;
///
/// // This string is valid as UTF-8 or CESU-8, so it doesn't change,
/// // and we can convert it without allocating memory.
/// assert_eq!(Cow::Borrowed("aé日"),
///            from_cesu8("aé日".as_bytes()).unwrap());
///
/// // This string is CESU-8 data containing a 6-byte surrogate pair,
/// // which becomes a 4-byte UTF-8 string.
/// let data = &[0xED, 0xA0, 0x81, 0xED, 0xB0, 0x81];
/// assert_eq!(Cow::Borrowed("\u{10401}"),
///            from_cesu8(data).unwrap());
/// ```
#[ensures(decoder_specs::decode_result(result, bytes@, false))]
pub fn from_cesu8(bytes: &[u8]) -> Result<Cow<str>, Cesu8DecodingError> {
    from_cesu8_internal(bytes, Variant::Standard)
}

/// Convert Java's modified UTF-8 data to a Rust string, re-encoding only if
/// necessary. Returns an error if the data cannot be represented as valid
/// UTF-8.
///
/// ```
/// use std::borrow::Cow;
/// use cesu8::from_java_cesu8;
///
/// // This string is valid as UTF-8 or modified UTF-8, so it doesn't change,
/// // and we can convert it without allocating memory.
/// assert_eq!(Cow::Borrowed("aé日"),
///            from_java_cesu8("aé日".as_bytes()).unwrap());
///
/// // This string is modified UTF-8 data containing a 6-byte surrogate pair,
/// // which becomes a 4-byte UTF-8 string.
/// let data = &[0xED, 0xA0, 0x81, 0xED, 0xB0, 0x81];
/// assert_eq!(Cow::Borrowed("\u{10401}"),
///            from_java_cesu8(data).unwrap());
///
/// // This string is modified UTF-8 data containing null code-points.
/// let data = &[0xC0, 0x80, 0xC0, 0x80];
/// assert_eq!(Cow::Borrowed("\0\0"),
///            from_java_cesu8(data).unwrap());
/// ```
#[ensures(decoder_specs::decode_result(result, bytes@, true))]
pub fn from_java_cesu8(bytes: &[u8]) -> Result<Cow<str>, Cesu8DecodingError> {
    from_cesu8_internal(bytes, Variant::Java)
}

/// Do the actual work of decoding.
#[ensures(decoder_specs::decode_result(result, bytes@, decoder_specs::java_variant(variant)))]
fn from_cesu8_internal(bytes: &[u8], variant: Variant) ->
    Result<Cow<str>, Cesu8DecodingError>
{
    match from_utf8(bytes) {
        Ok(str) => {
            proof_assert! { decoder_specs::ordinary_utf8(bytes@) };
            Ok(Cow::Borrowed(str))
        }
        _ => {
            let java = snapshot! { decoder_specs::java_variant(variant) };
            let expected = snapshot! { decoder_lemmas::fallback(bytes@, *java) };
            proof_assert! { decoder_lemmas::fallback_witness(bytes@, *java); true };
            let mut decoded = Vec::with_capacity(bytes.len());
            let mut iter = bytes.iter();
            proof_assert! { iter@@ == bytes@ && decoded@ == Seq::empty() };
            if decode_from_iter(&mut decoded, &mut iter, variant) {
                proof_assert! {
                    match *expected {
                        Some(chars) => decoded@ == chars.to_bytes(),
                        None => false,
                    }
                };
                proof_assert! { decoder_specs::ordinary_utf8(decoded@) };
                // Keep this assertion in debug mode only.  It's important
                // that this assertion is true, because Rust assumes that
                // all UTF-8 strings are valid.
                debug_assert!(from_utf8(&decoded[..]).is_ok());
                let text = unsafe { String::from_utf8_unchecked(decoded) };
                proof_assert! {
                    creusot_std::std::string::injective_to_bytes();
                    match *expected {
                        Some(chars) => text@ == chars,
                        None => false,
                    }
                };
                Ok(Cow::Owned(text))
            } else {
                proof_assert! { *expected == None };
                Err(Cesu8DecodingError)
            }
        }
    }
}

#[test]
fn test_from_cesu8() {
    // The surrogate-encoded character below is from the ICU library's
    // icu/source/test/testdata/conversion.txt test case.
    let data = &[0x4D, 0xE6, 0x97, 0xA5, 0xED, 0xA0, 0x81, 0xED, 0xB0, 0x81, 0x7F];
    assert_eq!(Cow::Borrowed("M日\u{10401}\u{7F}"),
               from_cesu8(data).unwrap());

    // We used to have test data from the CESU-8 specification, but when we
    // worked it through manually, we got the wrong answer:
    //
    // Input: [0xED, 0xAE, 0x80, 0xED, 0xB0, 0x80]
    // Binary: 11101101 10101110 10000000 11101101 10110000 10000000
    //
    // 0b1101_101110_000000 -> 0xDB80
    // 0b1101_110000_000000 -> 0xDC00
    //
    // ((0xDB80 - 0xD800) << 10) | (0xDC00 - 0xDC00) -> 0xE0000
    // 0x10000 + 0xE0000 -> 0xF0000
    //
    // The spec claims that we are supposed to get 0x10000, not 0xF0000.
    // Since I can't reconcile this example data with the text of the
    // specification, I decided to use a test character from ICU instead.
}

// Our internal decoder, based on Rust's is_utf8 implementation.
#[ensures(match decoder_lemmas::fallback(iter@@, decoder_specs::java_variant(variant)) {
    None => !result,
    Some(chars) => result && (^iter)@@.len() == 0 &&
        (^decoded)@ == decoded@.concat(chars.to_bytes()),
})]
fn decode_from_iter(
    decoded: &mut Vec<u8>, iter: &mut slice::Iter<u8>, variant: Variant)
    -> bool
{
    let source = snapshot! { iter@@ };
    let base = snapshot! { decoded@ };
    let java = snapshot! { decoder_specs::java_variant(variant) };
    let mut prefix = snapshot! { Seq::<char>::empty() };
    proof_assert! {
        decoder_specs::prepend_empty(decoder_lemmas::fallback(*source, *java));
        true
    };


    #[invariant(decoded@ == (*base).concat((*prefix).to_bytes()))]
    #[invariant(decoder_lemmas::fallback(*source, *java) ==
        decoder_specs::prepend(*prefix, decoder_lemmas::fallback(iter@@, *java)))]
    loop {
        let before = snapshot! { iter@@ };
        let first = match decoder_specs::next_byte(iter) {
            Some(byte) => byte,
            None => {
                proof_assert! {
                    decoder_specs::prepend_end(*prefix);
                    decoder_lemmas::fallback(iter@@, *java) == Some(Seq::empty())
                };
                proof_assert! { decoder_lemmas::fallback(*source, *java) == Some(*prefix) };
                return true;
            }
        };
        proof_assert! { (*before).tail().push_front(first) == *before };
        if !decode_one(decoded, iter, &variant, first) {
            proof_assert! { decoder_specs::step(*before, *java) == None };
            return false;
        }
        let next_prefix = snapshot! {
            match decoder_specs::step(*before, *java) {
                Some((width, n)) => (*prefix).push_back(decoder_specs::scalar_char(n)),
                None => *prefix,
            }
        };
        proof_assert! {
            match decoder_specs::step(*before, *java) {
                Some((width, n)) => {
                    let scalar = decoder_specs::scalar_char(n);
                    decoder_lemmas::fallback_step(*before, *java, width, n);
                    decoder_specs::append_scalar(*prefix, scalar);
                    (*base).concat_assoc((*prefix).to_bytes(), scalar.to_utf8());
                    decoder_specs::prepend_cons(*prefix, scalar,
                        decoder_lemmas::fallback(iter@@, *java));
                }
                None => (),
            };
            decoded@ == (*base).concat((*next_prefix).to_bytes())
        };
        prefix = next_prefix;
    }
}

#[ensures(decoder_specs::token_observation(
    iter@@.push_front(first), (^iter)@@, decoded@, (^decoded)@,
    decoder_specs::java_variant(*variant), result,
))]
fn decode_one(decoded: &mut Vec<u8>, iter: &mut slice::Iter<u8>, variant: &Variant, first: u8) -> bool {
    let input = snapshot! { iter@@.push_front(first) };
    let mut read = snapshot! { 1 };
    let java = snapshot! { decoder_specs::java_variant(*variant) };
    proof_assert! {
        decoder_specs::first_suffix(iter@@, first);
        iter@@ == (*input).subsequence(*read, (*input).len()) && (*input)[0] == first
    };
    macro_rules! err {
        () => {{
            proof_assert! { decoder_specs::step(*input, *java) == None };
            return false;
        }}
    }
    macro_rules! success {
        ($width:literal, $($value:tt)+) => {{
            proof_assert! {
                let value = $($value)+;
                decoder_specs::step(*input, *java) == Some(($width, value)) &&
                    decoder_specs::scalar(value) &&
                    iter@@ == (*input).subsequence($width, (*input).len())
            };
            return true;
        }}
    }
    macro_rules! next {
        () => {
            {
                let pending = snapshot! { iter@@ };
                match decoder_specs::next_byte(iter) {
                    Some(byte) => {
                        proof_assert! {
                            decoder_specs::advance_suffix(*input, *read, *pending);
                            *read < (*input).len() && byte == (*input)[*read] &&
                            iter@@ == (*input).subsequence(*read + 1, (*input).len())
                        };
                        read = snapshot! { *read + 1 };
                        byte
                    }
                    // We needed data, but there was none: error!
                    None => {
                        proof_assert! { (*input).len() == *read };
                        err!();
                    }
                }
            }
        }
    }
    macro_rules! next_cont {
        () => {
            {
                let byte = next!();
                if decoder_specs::continuation_byte(byte) { byte } else { err!() }
            }
        }
    }

    if *variant == Variant::Java && first == 0 {
        // Java's modified UTF-8 should never contain \0 directly.
        err!();
    } else if first < 128 {
        // Pass ASCII through directly.
        proof_assert! { decoder_specs::append_ascii(decoded@, first); true };
        decoded.push(first);
        success!(1, first@);
    } else if first == 0xc0 && *variant == Variant::Java {
        match next!() {
            0x80 => {
                proof_assert! { decoder_specs::append_ascii(decoded@, 0u8); true };
                decoded.push(0);
                success!(2, 0);
            }
            _ => err!(),
        }
    } else {
        let w = utf8_char_width(first);
        let second = next_cont!();
        match w {
            // Two-byte sequences can be used directly.
            2 => {
                let output = [first, second];
                proof_assert! { decoder_specs::two_byte_output(first, second, output@); true };
                decoder_specs::extend_bytes(decoded, &output);
                success!(2, (first@ - 192) * 64 + second@ - 128);
            }
            3 => {
                let third = next_cont!();
                match (first, second) {
                    // These are valid UTF-8, so pass them through.
                    (0xE0         , 0xA0 ... 0xBF) |
                    (0xE1 ... 0xEC, 0x80 ... 0xBF) |
                    (0xED         , 0x80 ... 0x9F) |
                    (0xEE ... 0xEF, 0x80 ... 0xBF) => {
                        let output = [first, second, third];
                        proof_assert! { decoder_specs::three_byte_output(first, second, third, output@); true };
                        decoder_specs::extend_bytes(decoded, &output);
                        success!(3, (first@ - 224) * 4096 + (second@ - 128) * 64 + third@ - 128);
                    }
                    // First half a surrogate pair, so decode.
                    (0xED         , 0xA0 ... 0xAF) => {
                        if next!() != 0xED { err!() }
                        let fifth = next_cont!();
                        if fifth < 0xB0 || 0xBF < fifth { err!() }
                        let sixth = next_cont!();
                        let s = dec_surrogates(second, third, fifth, sixth);
                        proof_assert! {
                            decoder_specs::supplementary_output(
                                decoder_specs::supplementary(second@, third@, fifth@, sixth@), s@);
                            true
                        };
                        decoder_specs::extend_bytes(decoded, &s);
                        success!(6, decoder_specs::supplementary(second@, third@, fifth@, sixth@));
                    }
                    _ => err!()
                }
            }
            _ => err!()
        }
    }
}

/// Convert the two trailing bytes from a CESU-8 surrogate to a regular
/// surrogate value.
#[ensures(result@ == 0xD000 + (second@ % 64) * 64 + third@ % 64)]
#[bitwise_proof]
fn dec_surrogate(second: u8, third: u8) -> u32 {
    0xD000u32 | ((second & CONT_MASK) as u32) << 6 | (third & CONT_MASK) as u32
}

#[logic]
#[bitwise_proof]
#[requires(high@ < 1024 && low@ < 1024)]
#[ensures((((high << 10u32) | low)@) == high@ * 1024 + low@)]
fn surrogate_pair_payload(high: u32, low: u32) {
    proof_assert!(((high << 10u32) | low) == ((high << 10u32) + low));
    proof_assert!((high << 10u32)@ == high@ * 1024);
}

#[logic]
#[bitwise_proof]
#[requires(c@ <= 0x10FFFF)]
#[ensures((c & 0x3fu32)@ == c@ % 64)]
fn low_utf8_digit(c: u32) {
    pearlite! {
        let low = c & 0x3fu32;
        let high = c >> 6u32;
        let shifted = high << 6u32;
        proof_assert!(low@ < 64);
        proof_assert!(high@ == c@ / 64);
        proof_assert!(shifted@ == high@ * 64);
        proof_assert!(c == shifted | low);
        proof_assert!(shifted | low == shifted + low);
        proof_assert!(c@ == shifted@ + low@);
    }
}

#[logic]
#[bitwise_proof]
#[requires(c@ <= 0x10FFFF)]
#[ensures(((c & 0xfc0u32) >> 6u32)@ == (c@ / 64) % 64)]
#[ensures(((c & 0x3f000u32) >> 12u32)@ == (c@ / 4096) % 64)]
fn middle_utf8_digits(c: u32) {
    proof_assert!(((c & 0xfc0u32) >> 6u32) == ((c >> 6u32) & 0x3fu32));
    proof_assert!(((c & 0x3f000u32) >> 12u32) == ((c >> 12u32) & 0x3fu32));
    proof_assert!((c >> 6u32)@ == c@ / 64);
    proof_assert!((c >> 12u32)@ == c@ / 4096);
    proof_assert!({
        low_utf8_digit(c >> 6u32);
        ((c >> 6u32) & 0x3fu32)@ == (c >> 6u32)@ % 64
    });
    proof_assert!({
        low_utf8_digit(c >> 12u32);
        ((c >> 12u32) & 0x3fu32)@ == (c >> 12u32)@ % 64
    });
}

/// Convert the bytes from a CESU-8 surrogate pair into a valid UTF-8
/// sequence.  Assumes input is valid.
#[requires(160 <= second@ && second@ <= 175)]
#[requires(128 <= third@ && third@ <= 191)]
#[requires(176 <= fifth@ && fifth@ <= 191)]
#[requires(128 <= sixth@ && sixth@ <= 191)]
#[ensures({
    let c = decoder_specs::supplementary(second@, third@, fifth@, sixth@);
    result@[0]@ == 240 + c / 262144 &&
    result@[1]@ == 128 + (c / 4096) % 64 &&
    result@[2]@ == 128 + (c / 64) % 64 &&
    result@[3]@ == 128 + c % 64
})]
#[bitwise_proof]
fn dec_surrogates(second: u8, third: u8, fifth: u8, sixth: u8) -> [u8; 4] {
    // Convert to a 32-bit code point.
    let s1 = dec_surrogate(second, third);
    let s2 = dec_surrogate(fifth, sixth);
    proof_assert!(second@ % 64 == second@ - 128 && third@ % 64 == third@ - 128);
    proof_assert!(fifth@ % 64 == fifth@ - 128 && sixth@ % 64 == sixth@ - 128);
    proof_assert!(s1@ == 0xD000 + (second@ - 128) * 64 + third@ - 128);
    proof_assert!(s2@ == 0xD000 + (fifth@ - 128) * 64 + sixth@ - 128);
    proof_assert!(0xD800 <= s1@ && s1@ < 0xDC00);
    proof_assert!(0xDC00 <= s2@ && s2@ < 0xE000);
    proof_assert!({
        surrogate_pair_payload(s1 - 0xD800u32, s2 - 0xDC00u32);
        (((s1 - 0xD800u32) << 10u32) | (s2 - 0xDC00u32))@
            == (s1@ - 0xD800) * 1024 + s2@ - 0xDC00
    });
    let c = 0x10000 + (((s1 - 0xD800) << 10) | (s2 - 0xDC00));
    //println!("{:0>8b} {:0>8b} {:0>8b} -> {:0>16b}", 0xEDu8, second, third, s1);
    //println!("{:0>8b} {:0>8b} {:0>8b} -> {:0>16b}", 0xEDu8, fifth, sixth, s2);
    //println!("-> {:0>32b}", c);
    assert!(0x010000 <= c && c <= 0x10FFFF);
    proof_assert!(c@ == 0x10000 + (s1@ - 0xD800) * 1024 + s2@ - 0xDC00);
    proof_assert!(c@ == decoder_specs::supplementary(second@, third@, fifth@, sixth@));
    proof_assert!({ low_utf8_digit(c); (c & 0x3fu32)@ == c@ % 64 });
    proof_assert!({
        middle_utf8_digits(c);
        ((c & 0xfc0u32) >> 6u32)@ == (c@ / 64) % 64
            && ((c & 0x3f000u32) >> 12u32)@ == (c@ / 4096) % 64
    });
    proof_assert!(((c & 0x1c0000u32) >> 18u32)@ == c@ / 262144);

    // Convert to UTF-8.
    // 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx
    [0b1111_0000u8 | ((c & 0b1_1100_0000_0000_0000_0000) >> 18) as u8,
     TAG_CONT_U8   | ((c & 0b0_0011_1111_0000_0000_0000) >> 12) as u8,
     TAG_CONT_U8   | ((c & 0b0_0000_0000_1111_1100_0000) >>  6) as u8,
     TAG_CONT_U8   | ((c & 0b0_0000_0000_0000_0011_1111)      ) as u8]
}

/// Convert a Rust `&str` to CESU-8 bytes.
///
/// ```
/// use std::borrow::Cow;
/// use cesu8::to_cesu8;
///
/// // This string is valid as UTF-8 or CESU-8, so it doesn't change,
/// // and we can convert it without allocating memory.
/// assert_eq!(Cow::Borrowed("aé日".as_bytes()), to_cesu8("aé日"));
///
/// // This string is a 4-byte UTF-8 string, which becomes a 6-byte CESU-8
/// // vector.
/// assert_eq!(Cow::Borrowed(&[0xED, 0xA0, 0x81, 0xED, 0xB0, 0x81]),
///            to_cesu8("\u{10401}"));
/// ```
#[ensures(encode_model::output(result, text@, false))]
pub fn to_cesu8(text: &str) -> Cow<[u8]> {
    proof_assert!({ encode_model::lift_compatibility(text@, false); true });
    if is_valid_cesu8(text) {
        proof_assert!({ encode_model::compatible_encoding(text@, false); true });
        Cow::Borrowed(text.as_bytes())
    } else {
        Cow::Owned(to_cesu8_internal(text, Variant::Standard))
    }
}

/// Convert a Rust `&str` to Java's modified UTF-8 bytes.
///
/// ```
/// use std::borrow::Cow;
/// use cesu8::to_java_cesu8;
///
/// // This string is valid as UTF-8 or CESU-8, so it doesn't change,
/// // and we can convert it without allocating memory.
/// assert_eq!(Cow::Borrowed("aé日".as_bytes()), to_java_cesu8("aé日"));
///
/// // This string is a 4-byte UTF-8 string, which becomes a 6-byte modified
/// // UTF-8 vector.
/// assert_eq!(Cow::Borrowed(&[0xED, 0xA0, 0x81, 0xED, 0xB0, 0x81]),
///            to_java_cesu8("\u{10401}"));
///
/// // This string contains null, which becomes 2-byte modified UTF-8 encoding
/// assert_eq!(Cow::Borrowed(&[0xC0, 0x80, 0xC0, 0x80]),
///            to_java_cesu8("\0\0"));
/// ```
#[ensures(encode_model::output(result, text@, true))]
pub fn to_java_cesu8(text: &str) -> Cow<[u8]> {
    proof_assert!({ encode_model::lift_compatibility(text@, true); true });
    if is_valid_java_cesu8(text) {
        proof_assert!({ encode_model::compatible_encoding(text@, true); true });
        Cow::Borrowed(text.as_bytes())
    } else {
        Cow::Owned(to_cesu8_internal(text, Variant::Java))
    }
}

#[ensures(result@ == encode_model::encode_chars(text@, decoder_specs::java_variant(variant)))]
fn to_cesu8_internal(text: &str, variant: Variant) -> Vec<u8> {
    let bytes = text.as_bytes();
    let java = variant == Variant::Java;
    // The release expression is (len + len) >> 2. A valid byte slice
    // fits in isize::MAX bytes, so len / 2 gives the same capacity request.
    let mut encoded = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    let mut remaining = snapshot!(text@);
    #[invariant(i@ <= bytes@.len())]
    #[invariant(bytes@ == text@.to_bytes())]
    #[invariant(bytes@.subsequence(i@, bytes@.len()) == (*remaining).to_bytes())]
    #[invariant(encoded@.concat(encode_model::encode_chars(*remaining, java)) ==
        encode_model::encode_chars(text@, java))]
    while i < bytes.len() {
        proof_assert!((*remaining).len() > 0);
        let scalar = snapshot!((*remaining)[0]);
        let head = snapshot!((*scalar).to_utf8());
        let tail = snapshot!((*remaining).tail());
        proof_assert!({
            encode_model::split_encoding(*remaining, java);
            encode_model::utf8_layout(*scalar)
                && (*remaining).to_bytes() == (*head).concat((*tail).to_bytes())
                && encode_model::encode_chars(*remaining, java) ==
                    encode_model::encode_token(*scalar, java).concat(
                        encode_model::encode_chars(*tail, java))
        });
        proof_assert!({
            encode_model::advance_bytes(bytes@, i@, *head, (*tail).to_bytes());
            i@ + (*head).len() <= bytes@.len()
                && bytes@.subsequence(i@, i@ + (*head).len()) == *head
                && bytes@.subsequence(i@ + (*head).len(), bytes@.len()) == (*tail).to_bytes()
        });
        proof_assert!(bytes@[i@] == (*head)[0]);
        let width = utf8_char_width(bytes[i]);
        proof_assert!(width@ == (*head).len());
        assert!(width <= 4);
        assert!(i + width <= bytes.len());
        let chunk = &bytes[i..i + width];
        proof_assert!(chunk@ == *head);
        let previous = snapshot!(encoded@);
        append_encoded_scalar(&mut encoded, chunk, java, scalar);
        proof_assert!({
            (*previous).concat_assoc(encode_model::encode_token(*scalar, java),
                                      encode_model::encode_chars(*tail, java));
            encoded@.concat(encode_model::encode_chars(*tail, java)) ==
                encode_model::encode_chars(text@, java)
        });
        ghost! { remaining = tail; };
        i += width;
    }
    proof_assert!((*remaining).len() == 0);
    encoded
}

#[requires(chunk@ == (*scalar).to_utf8())]
#[requires(encode_model::utf8_layout(*scalar))]
#[ensures((^encoded)@ == encoded@.concat(encode_model::encode_token(*scalar, java)))]
fn append_encoded_scalar(encoded: &mut Vec<u8>, chunk: &[u8], java: bool, scalar: Snapshot<char>) {
    if java && chunk[0] == 0 {
        encoded.push(0xc0);
        encoded.push(0x80);
    } else if chunk.len() == 1 {
        encoded.push(chunk[0]);
    } else if chunk.len() != 4 {
        decoder_specs::extend_bytes(encoded, chunk);
    } else {
        let c = ((chunk[0] as u32 - 240) * 262144)
            + ((chunk[1] as u32 - 128) * 4096)
            + ((chunk[2] as u32 - 128) * 64)
            + (chunk[3] as u32 - 128);
        proof_assert!(c@ == (*scalar)@);
        let payload = c - 65536;
        let high = (0xD800 + payload / 1024) as u16;
        let low = (0xDC00 + payload % 1024) as u16;
        let first = enc_surrogate(high);
        let second = enc_surrogate(low);
        proof_assert!(first@.concat(second@) == encode_model::encode_token(*scalar, java));
        decoder_specs::extend_bytes(encoded, &first);
        decoder_specs::extend_bytes(encoded, &second);
    }
}

#[logic(open)]
pub(crate) fn compatible_bytes(bytes: Seq<u8>, java: bool) -> bool {
    pearlite! {
        forall<i: Int> 0 <= i && i < bytes.len() ==>
            !(240 <= bytes[i]@ && bytes[i]@ <= 244) && (!java || bytes[i]@ != 0)
    }
}

/// Check whether a Rust string contains valid CESU-8 data.
#[ensures(result == compatible_bytes(text@.to_bytes(), false))]
pub fn is_valid_cesu8(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut i = 0;
    #[invariant(i@ <= bytes@.len())]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==> !(240 <= bytes@[j]@ && bytes@[j]@ <= 244))]
    while i < bytes.len() {
        let b = bytes[i];
        if utf8_char_width(b) > 3 {
            return false;
        }
        i += 1;
    }
    true
}

#[ensures(result == pearlite! { forall<i: Int> 0 <= i && i < bytes@.len() ==> bytes@[i]@ != 0 })]
fn no_null(bytes: &[u8]) -> bool {
    let mut i = 0;
    #[invariant(i@ <= bytes@.len())]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==> bytes@[j]@ != 0)]
    while i < bytes.len() {
        if bytes[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Check whether a Rust string contains valid Java's modified UTF-8 data.
#[ensures(result == compatible_bytes(text@.to_bytes(), true))]
pub fn is_valid_java_cesu8(text: &str) -> bool {
    no_null(text.as_bytes()) && is_valid_cesu8(text)
}

#[test]
fn test_valid_cesu8() {
    assert!(is_valid_cesu8("aé日"));
    assert!(is_valid_java_cesu8("aé日"));
    assert!(!is_valid_cesu8("\u{10401}"));
    assert!(!is_valid_java_cesu8("\u{10401}"));
    assert!(is_valid_cesu8("\0\0"));
    assert!(!is_valid_java_cesu8("\0\0"));
}


/// Encode a single surrogate as CESU-8.
#[bitwise_proof]
#[requires(0xD800 <= surrogate@ && surrogate@ <= 0xDFFF)]
#[ensures(result@[0]@ == 237 &&
          result@[1]@ == 128 + (surrogate@ / 64) % 64 &&
          result@[2]@ == 128 + surrogate@ % 64)]
fn enc_surrogate(surrogate: u16) -> [u8; 3] {
    assert!(0xD800 <= surrogate && surrogate <= 0xDFFF);
    // 1110xxxx 10xxxxxx 10xxxxxx
    [0b11100000  | ((surrogate & 0b11110000_00000000) >> 12) as u8,
     TAG_CONT_U8 | ((surrogate & 0b00001111_11000000) >>  6) as u8,
     TAG_CONT_U8 | ((surrogate & 0b00000000_00111111)      ) as u8]
}
