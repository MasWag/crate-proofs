use std::borrow::Cow;

// These tests assert observed release behavior, including the discrepancy.
#[test]
fn utf8_fast_path_accepts_noncanonical_cesu8() {
    let text = "\u{10000}";
    assert!(matches!(cesu8::from_cesu8(text.as_bytes()), Ok(Cow::Borrowed(s)) if s == text));
    assert!(matches!(cesu8::from_java_cesu8(text.as_bytes()), Ok(Cow::Borrowed(s)) if s == text));
    assert_eq!(cesu8::to_cesu8(text).len(), 6);
    assert_eq!(cesu8::to_java_cesu8(text).len(), 6);
    assert!(!cesu8::is_valid_cesu8(text));
    assert!(!cesu8::is_valid_java_cesu8(text));
}

#[test]
fn java_raw_nul_acceptance_depends_on_unrelated_suffix() {
    assert!(matches!(cesu8::from_java_cesu8(b"\0"), Ok(Cow::Borrowed("\0"))));
    assert_eq!(cesu8::from_java_cesu8(&[0xc0, 0x80]).unwrap(), "\0");
    assert!(cesu8::from_java_cesu8(&[0, 0xc0, 0x80]).is_err());
    assert_eq!(cesu8::from_java_cesu8(&[0xc0, 0x80, 0xc0, 0x80]).unwrap(), "\0\0");
}

#[test]
fn four_byte_utf8_acceptance_depends_on_unrelated_suffix() {
    let mut mixed = "\u{10000}".as_bytes().to_vec();
    mixed.extend_from_slice(&[0xed, 0xa0, 0x80, 0xed, 0xb0, 0x80]);
    assert!(cesu8::from_cesu8(&mixed).is_err());
    assert!(cesu8::from_java_cesu8(&mixed).is_err());
    let canonical = cesu8::to_cesu8("\u{10000}\u{10000}");
    assert_eq!(cesu8::from_cesu8(&canonical).unwrap(), "\u{10000}\u{10000}");
}
