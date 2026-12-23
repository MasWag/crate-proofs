use std::borrow::Cow;
use std::error::Error;
use std::fmt::Debug;

use cesu8 as subject;
use cesu8_release as release;

fn compare_cow<T>(actual: Cow<'_, T>, expected: Cow<'_, T>, context: impl Debug)
where
    T: ?Sized + ToOwned + Debug + PartialEq,
{
    assert_eq!(actual.as_ref(), expected.as_ref(), "{context:?}");
    assert_eq!(
        matches!(actual, Cow::Borrowed(_)),
        matches!(expected, Cow::Borrowed(_)),
        "{context:?}"
    );
}

fn compare_decode(bytes: &[u8], java: bool) {
    let (actual, expected) = if java {
        (
            subject::from_java_cesu8(bytes),
            release::from_java_cesu8(bytes),
        )
    } else {
        (subject::from_cesu8(bytes), release::from_cesu8(bytes))
    };
    let context = (bytes, java);
    match (actual, expected) {
        (Ok(actual), Ok(expected)) => compare_cow(actual, expected, context),
        (Err(actual), Err(expected)) => {
            assert_eq!(actual.to_string(), expected.to_string(), "{context:?}");
            assert_eq!(
                format!("{actual:?}"),
                format!("{expected:?}"),
                "{context:?}"
            );
            assert_eq!(
                actual.source().is_none(),
                expected.source().is_none(),
                "{context:?}"
            );
        }
        (actual, expected) => panic!("{context:?}: {actual:?} != {expected:?}"),
    }
}

fn compare_text(text: &str) {
    for java in [false, true] {
        let (actual, expected, actual_valid, expected_valid) = if java {
            (
                subject::to_java_cesu8(text),
                release::to_java_cesu8(text),
                subject::is_valid_java_cesu8(text),
                release::is_valid_java_cesu8(text),
            )
        } else {
            (
                subject::to_cesu8(text),
                release::to_cesu8(text),
                subject::is_valid_cesu8(text),
                release::is_valid_cesu8(text),
            )
        };
        compare_decode(expected.as_ref(), java);
        compare_decode(text.as_bytes(), java);
        compare_cow(actual, expected, (text, java));
        assert_eq!(actual_valid, expected_valid, "{text:?}, Java mode {java}");
    }
}

#[test]
fn all_unicode_scalars_match_the_release() {
    let mut utf8 = [0; 4];
    for scalar in (0..=0x10FFFF).filter_map(char::from_u32) {
        compare_text(scalar.encode_utf8(&mut utf8));
    }
}

#[test]
fn mixed_strings_and_decoder_suffixes_match_the_release() {
    let mixed = [
        "",
        "ascii",
        "\0ascii\0",
        "a\u{7F}\u{80}\u{7FF}\u{800}\u{D7FF}\u{E000}\u{FFFF}",
        "\u{10000}\u{10FFFF}",
        "\0\u{10FFFF}é日\0\u{10000}\0",
    ];
    let suffixes: &[&[u8]] = &[
        &[],
        &[0x00],
        &[0x80],
        &[0xC0, 0x80],
        &[0xC0, 0x81],
        &[0xC2],
        &[0xE0, 0x9F, 0xBF],
        &[0xED, 0xA0, 0x80],
        &[0xED, 0xB0, 0x80],
        &[0xED, 0xA0, 0x80, 0xED, 0xAF, 0xBF],
        &[0xED, 0xB0, 0x80, 0xED, 0xA0, 0x80],
        &[0xED, 0xA0, 0x80, 0xED, 0xB0],
        &[0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80],
    ];
    for text in mixed {
        compare_text(text);
        let repeated = text.repeat(128);
        compare_text(&repeated);
        for java in [false, true] {
            let canonical = if java {
                release::to_java_cesu8(&repeated)
            } else {
                release::to_cesu8(&repeated)
            };
            for prefix in [repeated.as_bytes(), canonical.as_ref()] {
                for suffix in suffixes {
                    let mut input = prefix.to_vec();
                    input.extend_from_slice(suffix);
                    compare_decode(&input, java);
                }
            }
        }
    }
}

#[test]
fn all_zero_one_and_two_byte_inputs_match_the_release() {
    for java in [false, true] {
        compare_decode(&[], java);
        for first in u8::MIN..=u8::MAX {
            compare_decode(&[first], java);
            for second in u8::MIN..=u8::MAX {
                compare_decode(&[first, second], java);
            }
        }
    }
}

#[test]
fn deterministic_long_byte_inputs_match_the_release() {
    let mut state = 0x6D2B_79F5_u32;
    for length in [3, 6, 16, 63, 256, 1024, 4096] {
        for _ in 0..256 {
            let input: Vec<u8> = (0..length)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 17;
                    state ^= state << 5;
                    state as u8
                })
                .collect();
            compare_decode(&input, false);
            compare_decode(&input, true);
        }
    }
}
