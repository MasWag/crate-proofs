extern crate cesu8;

use std::borrow::Cow;

use cesu8::{
    from_cesu8, from_java_cesu8, is_valid_cesu8, is_valid_java_cesu8, to_cesu8, to_java_cesu8,
};

fn encode_utf16_unit(unit: u16, java: bool, output: &mut [u8]) -> usize {
    match unit {
        0 if java => {
            output[..2].copy_from_slice(&[0xC0, 0x80]);
            2
        }
        0..=0x7F => {
            output[0] = unit as u8;
            1
        }
        0x80..=0x7FF => {
            output[..2].copy_from_slice(&[(0xC0 + unit / 64) as u8, (0x80 + unit % 64) as u8]);
            2
        }
        _ => {
            output[..3].copy_from_slice(&[
                (0xE0 + unit / 4096) as u8,
                (0x80 + (unit / 64) % 64) as u8,
                (0x80 + unit % 64) as u8,
            ]);
            3
        }
    }
}

fn expected_encoding(text: &str, java: bool, output: &mut [u8]) -> usize {
    let mut length = 0;
    for unit in text.encode_utf16() {
        length += encode_utf16_unit(unit, java, &mut output[length..]);
    }
    length
}

fn check_canonical_encoding(text: &str, java: bool, output: &mut [u8]) {
    let length = expected_encoding(text, java, output);
    let expected = &output[..length];
    let can_borrow = text.as_bytes() == expected;
    let (encoded, decoded, compatible) = if java {
        (
            to_java_cesu8(text),
            from_java_cesu8(expected),
            is_valid_java_cesu8(text),
        )
    } else {
        (to_cesu8(text), from_cesu8(expected), is_valid_cesu8(text))
    };
    let context = || (text, java);
    assert_eq!(encoded.as_ref(), expected, "{:?}", context());
    assert_eq!(compatible, can_borrow, "{:?}", context());
    assert_eq!(
        matches!(encoded, Cow::Borrowed(_)),
        can_borrow,
        "{:?}",
        context()
    );
    let decoded = decoded.unwrap_or_else(|error| panic!("{:?}: {}", context(), error));
    assert_eq!(decoded.as_ref(), text, "{:?}", context());
    assert_eq!(
        matches!(decoded, Cow::Borrowed(_)),
        can_borrow,
        "{:?}",
        context()
    );
}

#[test]
fn every_unicode_scalar_matches_an_independent_encoding_oracle() {
    let mut utf8 = [0; 4];
    let mut output = [0; 6];
    for scalar in (0..=0x10FFFF).filter_map(char::from_u32) {
        let text = scalar.encode_utf8(&mut utf8);
        check_canonical_encoding(text, false, &mut output);
        check_canonical_encoding(text, true, &mut output);
    }
}

#[test]
fn canonical_encodings_preserve_scalar_order_in_strings() {
    for text in [
        "",
        "a\u{7F}\u{80}\u{7FF}\u{800}\u{D7FF}\u{E000}\u{FFFF}",
        "\0aé日\0",
        "a\u{10000}\u{10FFFF}é日",
        "\0\u{10000}a\u{10FFFF}\0日",
    ] {
        let mut output = vec![0; text.encode_utf16().count() * 3];
        check_canonical_encoding(text, false, &mut output);
        check_canonical_encoding(text, true, &mut output);
    }
}

#[test]
fn malformed_utf16_encodings_are_rejected() {
    let malformed: &[&[u8]] = &[
        &[0x80],
        &[0xC2],
        &[0xE0, 0x9F, 0xBF],
        &[0xED, 0xA0, 0x80],
        &[0xED, 0xB0, 0x80],
        &[0xED, 0xA0, 0x80, 0xED, 0xAF, 0xBF],
        &[0xED, 0xB0, 0x80, 0xED, 0xA0, 0x80],
        &[0xED, 0xA0, 0x80, 0xED, 0xB0],
    ];
    for bytes in malformed {
        assert!(from_cesu8(bytes).is_err(), "{:02X?}", bytes);
        assert!(from_java_cesu8(bytes).is_err(), "{:02X?}", bytes);
    }
    assert!(from_cesu8(&[0xC0, 0x80]).is_err());
    assert!(from_java_cesu8(&[0xC0, 0x81]).is_err());
}
