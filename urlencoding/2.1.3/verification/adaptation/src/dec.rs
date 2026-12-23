use std::borrow::Cow;
use std::string::FromUtf8Error;

#[inline]
pub(crate) fn from_hex_digit(digit: u8) -> Option<u8> {
    if digit < b'0' {
        None
    } else if digit <= b'9' {
        Some(digit - b'0')
    } else if digit < b'A' {
        None
    } else if digit <= b'F' {
        Some(digit - (b'A' - 10))
    } else if digit < b'a' {
        None
    } else if digit <= b'f' {
        Some(digit - (b'a' - 10))
    } else {
        None
    }
}

/// Decode percent-encoded string assuming UTF-8 encoding.
///
/// If you need a `String`, call `.into_owned()` (not `.to_owned()`).
/// Unencoded `+` is preserved literally, and _not_ changed to a space.
pub fn decode(data: &str) -> Result<Cow<str>, FromUtf8Error> {
    match decode_binary(data.as_bytes()) {
        Cow::Borrowed(_) => Ok(Cow::Borrowed(data)),
        Cow::Owned(s) => Ok(Cow::Owned(String::from_utf8(s)?)),
    }
}

/// Decode percent-encoded string as binary data, in any encoding.
/// Unencoded `+` is preserved literally, and _not_ changed to a space.
pub fn decode_binary(data: &[u8]) -> Cow<[u8]> {
    if needs_decoding(data) {
        Cow::Owned(decode_owned(data))
    } else {
        Cow::Borrowed(data)
    }
}

fn needs_decoding(data: &[u8]) -> bool {
    let mut i = 0;
    while i < data.len() {
        if data[i] == b'%' {
            return true;
        }
        i += 1;
    }
    false
}

#[inline]
fn decode_step(data: &[u8], i: usize) -> (u8, usize) {
    let byte = data[i];
    if byte == b'%' && data.len() - i >= 3 {
        if let Some(high) = from_hex_digit(data[i + 1]) {
            if let Some(low) = from_hex_digit(data[i + 2]) {
                return (high * 16 + low, i + 3);
            }
        }
    }
    (byte, i + 1)
}

fn decode_owned(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    let mut i = 0;
    while i < data.len() {
        let (byte, next) = decode_step(data, i);
        out.push(byte);
        i = next;
    }
    out
}

#[test]
fn dec_borrows() {
    assert!(matches!(decode("hello"), Ok(Cow::Borrowed("hello"))));
    assert!(matches!(decode("hello%20"), Ok(Cow::Owned(s)) if s == "hello "));
    assert!(matches!(decode("%20hello"), Ok(Cow::Owned(s)) if s == " hello"));
}
