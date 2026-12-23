use creusot_std::prelude::*;
use std::borrow::Cow;

use super::decoder_lemmas::{canonical_ownership, fallback, fallback_canonical};
use super::decoder_specs::{decode_result, ordinary_utf8};
use super::encode_model::{compatible_encoding, compatible_scalars, encode_chars};
use super::{from_cesu8, from_java_cesu8, to_cesu8, to_java_cesu8, Cesu8DecodingError};

#[logic]
fn observes_round_trip(
    decoded: Result<Cow<'_, str>, Cesu8DecodingError>,
    chars: Seq<char>,
    java: bool,
) -> bool {
    pearlite! {
        match decoded {
            Ok(Cow::Borrowed(text)) => compatible_scalars(chars, java) && text@ == chars,
            Ok(Cow::Owned(text)) => !compatible_scalars(chars, java) && text@ == chars,
            Err(_) => false,
        }
    }
}

#[logic]
#[requires(decode_result(decoded, encode_chars(chars, java), java))]
#[ensures(observes_round_trip(decoded, chars, java))]
fn round_trip_model(
    decoded: Result<Cow<'_, str>, Cesu8DecodingError>,
    chars: Seq<char>,
    java: bool,
) {
    pearlite! {
        let bytes = encode_chars(chars, java);
        canonical_ownership(chars, java);
        proof_assert!(ordinary_utf8(bytes) == compatible_scalars(chars, java));
        match decoded {
            Ok(Cow::Borrowed(text)) => {
                proof_assert!(compatible_scalars(chars, java));
                compatible_encoding(chars, java);
                creusot_std::std::string::injective_to_bytes();
                proof_assert!(text@ == chars);
            }
            Ok(Cow::Owned(text)) => {
                proof_assert!(!compatible_scalars(chars, java));
                fallback_canonical(chars, java);
                fallback_canonical(text@, java);
                proof_assert!(encode_chars(text@, java) == bytes);
                proof_assert!(fallback(bytes, java) == Some(chars) &&
                    fallback(bytes, java) == Some(text@));
            }
            Err(_) => proof_assert!(exists<other: Seq<char>> encode_chars(other, java) == bytes),
        }
    }
}

pub(crate) fn cesu8_round_trip(text: &str) {
    let encoded = to_cesu8(text);
    let bytes = match &encoded {
        Cow::Borrowed(bytes) => *bytes,
        Cow::Owned(bytes) => &bytes[..],
    };
    proof_assert!(bytes@ == encode_chars(text@, false));
    let decoded = from_cesu8(bytes);
    proof_assert!({
        round_trip_model(decoded, text@, false);
        observes_round_trip(decoded, text@, false)
    });
}

pub(crate) fn java_cesu8_round_trip(text: &str) {
    let encoded = to_java_cesu8(text);
    let bytes = match &encoded {
        Cow::Borrowed(bytes) => *bytes,
        Cow::Owned(bytes) => &bytes[..],
    };
    proof_assert!(bytes@ == encode_chars(text@, true));
    let decoded = from_java_cesu8(bytes);
    proof_assert!({
        round_trip_model(decoded, text@, true);
        observes_round_trip(decoded, text@, true)
    });
}
