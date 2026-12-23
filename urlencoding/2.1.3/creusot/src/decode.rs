use creusot_std::prelude::*;
use std::borrow::Cow;
use std::string::FromUtf8Error;

#[logic(open)]
pub fn valid_utf8(bytes: Seq<u8>) -> bool {
    pearlite! { exists<chars: Seq<char>> chars.to_bytes() == bytes }
}

/// Abstract observer for the bytes retained by the standard library's UTF-8 error.
/// The external contract for `as_bytes` connects it to the concrete API.
#[logic(opaque)]
pub fn error_bytes(_error: FromUtf8Error) -> Seq<u8> {
    dead
}

extern_spec! {
    impl String {
        #[ensures(match result {
            Ok(s) => valid_utf8(bytes@) && s@.to_bytes() == bytes@,
            Err(error) => !valid_utf8(bytes@) && error_bytes(error) == bytes@,
        })]
        fn from_utf8(bytes: Vec<u8>) -> Result<String, FromUtf8Error>;
    }

    impl FromUtf8Error {
        #[ensures(result@ == error_bytes(*self))]
        fn as_bytes(&self) -> &[u8];
    }
}

#[cfg(creusot)]
#[ensures(result@ == error_bytes(*error))]
fn observe_error(error: &FromUtf8Error) -> &[u8] {
    error.as_bytes()
}

#[logic(open)]
pub fn hex(digit: u8) -> Option<u8> {
    pearlite! {
        if 48 <= digit@ && digit@ <= 57 { Some(digit - 48u8) }
        else if 65 <= digit@ && digit@ <= 70 { Some(digit - 55u8) }
        else if 97 <= digit@ && digit@ <= 102 { Some(digit - 87u8) }
        else { None }
    }
}

#[logic(open)]
pub fn escape(input: Seq<u8>, i: Int) -> Option<u8> {
    pearlite! {
        if input[i]@ == 37 && i + 2 < input.len() {
            match (hex(input[i + 1]), hex(input[i + 2])) {
                (Some(high), Some(low)) => Some(16u8 * high + low),
                _ => None,
            }
        } else { None }
    }
}

#[logic(open)]
pub fn has_percent(input: Seq<u8>) -> bool {
    pearlite! { exists<i: Int> 0 <= i && i < input.len() && input[i]@ == 37 }
}

#[logic(open)]
#[variant(input.len() - i)]
pub fn decode_suffix(input: Seq<u8>, i: Int) -> Seq<u8> {
    pearlite! {
        if 0 <= i && i < input.len() {
            match escape(input, i) {
                Some(value) => Seq::singleton(value)
                    .concat(decode_suffix(input, i + 3)),
                None => Seq::singleton(input[i]).concat(decode_suffix(input, i + 1)),
            }
        } else { Seq::empty() }
    }
}

#[logic]
#[requires(0 <= i && i <= input.len())]
#[requires(forall<j: Int> i <= j && j < input.len() ==> input[j]@ != 37)]
#[ensures(decode_suffix(input, i) == input.subsequence(i, input.len()))]
#[variant(input.len() - i)]
fn unchanged_suffix(input: Seq<u8>, i: Int) {
    if i < input.len() {
        unchanged_suffix(input, i + 1);
        let joined = Seq::singleton(input[i]).concat(input.subsequence(i + 1, input.len()));
        proof_assert!(forall<j: Int> 0 <= j && j < joined.len() ==>
            joined[j] == input.subsequence(i, input.len())[j]);
        proof_assert!(joined == input.subsequence(i, input.len()));
    }
}

#[ensures(match result {
    Some(value) => hex(digit) == Some(value) && value@ < 16,
    None => hex(digit) == None,
})]
#[inline]
fn from_hex_digit(digit: u8) -> Option<u8> {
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

/// Decode percent escapes and interpret the resulting bytes as UTF-8.
#[ensures(match result {
    Ok(Cow::Borrowed(text)) => !has_percent(data@.to_bytes())
        && text == data
        && valid_utf8(decode_suffix(data@.to_bytes(), 0))
        && text@.to_bytes() == decode_suffix(data@.to_bytes(), 0),
    Ok(Cow::Owned(text)) => has_percent(data@.to_bytes())
        && valid_utf8(decode_suffix(data@.to_bytes(), 0))
        && text@.to_bytes() == decode_suffix(data@.to_bytes(), 0),
    Err(error) => has_percent(data@.to_bytes())
        && !valid_utf8(decode_suffix(data@.to_bytes(), 0))
        && error_bytes(error) == decode_suffix(data@.to_bytes(), 0),
})]
pub fn decode(data: &str) -> Result<Cow<'_, str>, FromUtf8Error> {
    match decode_binary(data.as_bytes()) {
        Cow::Borrowed(_) => Ok(Cow::Borrowed(data)),
        Cow::Owned(bytes) => match String::from_utf8(bytes) {
            Ok(text) => Ok(Cow::Owned(text)),
            Err(error) => Err(error),
        },
    }
}

/// Decode percent escapes in bytes, preserving malformed escapes and literal .
#[ensures(match result {
    Cow::Borrowed(bytes) => !has_percent(data@) && bytes == data
        && bytes@ == decode_suffix(data@, 0),
    Cow::Owned(bytes) => has_percent(data@) && bytes@ == decode_suffix(data@, 0),
})]
pub fn decode_binary(data: &[u8]) -> Cow<'_, [u8]> {
    if needs_decoding(data) {
        Cow::Owned(decode_owned(data))
    } else {
        proof_assert! { let _ = unchanged_suffix(data@, 0); true };
        Cow::Borrowed(data)
    }
}

#[ensures(result == has_percent(data@))]
fn needs_decoding(data: &[u8]) -> bool {
    let mut i = 0;
    #[invariant(i@ <= data@.len())]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==> data@[j]@ != 37)]
    while i < data.len() {
        if data[i] == b'%' {
            return true;
        }
        i += 1;
    }
    false
}

#[requires(i@ < data@.len())]
#[ensures(i@ < result.1@ && result.1@ <= data@.len())]
#[ensures(decode_suffix(data@, i@)
    == Seq::singleton(result.0).concat(decode_suffix(data@, result.1@)))]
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

#[ensures(result@ == decode_suffix(data@, 0))]
fn decode_owned(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    let mut i = 0;
    #[invariant(i@ <= data@.len())]
    #[invariant(out@.len() <= i@)]
    #[invariant(out@.concat(decode_suffix(data@, i@)) == decode_suffix(data@, 0))]
    while i < data.len() {
        let (byte, next) = decode_step(data, i);
        proof_assert! { let _ = out@.concat_assoc(Seq::singleton(byte), decode_suffix(data@, next@)); true };
        out.push(byte);
        i = next;
    }
    out
}
