use creusot_std::prelude::*;
use std::borrow::Cow;

#[logic(open)]
pub fn safe(byte: u8) -> bool {
    pearlite! {
        48 <= byte@ && byte@ <= 57
            || 65 <= byte@ && byte@ <= 90
            || 97 <= byte@ && byte@ <= 122
            || byte@ == 45 || byte@ == 46 || byte@ == 95 || byte@ == 126
    }
}

#[logic(open)]
pub fn hex(digit: Int) -> Int {
    pearlite! { if digit < 10 { 48 + digit } else { 55 + digit } }
}

#[logic]
#[builtin("creusot.int.UInt8.of_int")]
pub fn byte_value(_: Int) -> u8 {
    dead
}

#[logic(open)]
pub fn escape(byte: u8) -> Seq<u8> {
    pearlite! {
        if safe(byte) {
            Seq::singleton(byte)
        } else {
            Seq::singleton(37u8)
                .push_back(byte_value(hex(byte@ / 16)))
                .push_back(byte_value(hex(byte@ % 16)))
        }
    }
}

#[logic(open)]
pub fn encoded_bytes(input: Seq<u8>) -> Seq<u8> {
    pearlite! { input.flat_map(|b: u8| escape(b)) }
}

#[logic(open)]
pub fn all_safe(input: Seq<u8>) -> bool {
    pearlite! { forall<i: Int> 0 <= i && i < input.len() ==> safe(input[i]) }
}

#[logic(open)]
pub fn cow_encoding(output: Cow<str>, input: Seq<u8>) -> bool {
    pearlite! {
        match output {
            Cow::Borrowed(s) => all_safe(input) && s@.to_bytes() == encoded_bytes(input),
            Cow::Owned(s) => !all_safe(input) && s@.to_bytes() == encoded_bytes(input),
        }
    }
}

extern_spec! {
    impl AsRef<[u8]> for str {
        #[ensures(result@ == self@.to_bytes())]
        fn as_ref(&self) -> &[u8];
    }

    impl String {
        #[ensures(result@.to_bytes() == Seq::empty())]
        fn new() -> String;

        #[requires(c@ < 128)]
        #[ensures(exists<b: u8> b@ == c@ && (^self)@.to_bytes() == self@.to_bytes().push_back(b))]
        fn push(&mut self, c: char);

    }

    mod std {
        mod str {
            #[requires(forall<i: Int> 0 <= i && i < v@.len() ==> v@[i]@ < 128)]
            #[ensures(result@.to_bytes() == v@)]
            unsafe fn from_utf8_unchecked(v: &[u8]) -> &str;
        }
    }
}

#[ensures(result == safe(byte))]
pub fn is_safe(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' | b'-' | b'.' | b'_' | b'~')
}

#[requires(digit@ < 16)]
#[ensures(result@ == hex(digit@))]
#[ensures(result == byte_value(hex(digit@)))]
pub fn hex_digit(digit: u8) -> u8 {
    if digit < 10 { b'0' + digit } else { b'A' - 10 + digit }
}

#[logic(opaque)]
#[requires(0 <= i && i < input.len())]
#[ensures(result)]
#[ensures(input.subsequence(0, i + 1) == input.subsequence(0, i).push_back(input[i]))]
#[ensures(encoded_bytes(input.subsequence(0, i + 1))
    == encoded_bytes(input.subsequence(0, i)).concat(escape(input[i])))]
fn encoding_step(input: Seq<u8>, i: Int) -> bool {
    let prefix = input.subsequence(0, i);
    proof_assert!(input.subsequence(0, i + 1).ext_eq(prefix.push_back(input[i])));
    prefix.flat_map_push_back(input[i], |b: u8| escape(b));
    true
}

#[ensures(result == all_safe(data@))]
#[ensures(result ==> encoded_bytes(data@) == data@)]
fn unchanged(data: &[u8]) -> bool {
    let mut i = 0;
    #[invariant(i@ <= data@.len())]
    #[invariant(forall<j: Int> 0 <= j && j < i@ ==> safe(data@[j]))]
    #[invariant(encoded_bytes(data@.subsequence(0, i@)) == data@.subsequence(0, i@))]
    while i < data.len() {
        let byte = data[i];
        if !is_safe(byte) {
            proof_assert!(!all_safe(data@));
            return false;
        }
        proof_assert!(encoding_step(data@, i@));
        proof_assert!(encoded_bytes(data@.subsequence(0, i@)).concat(Seq::singleton(byte))
            .ext_eq(data@.subsequence(0, i@).push_back(byte)));
        i += 1;
    }
    proof_assert!(data@.subsequence(0, i@).ext_eq(data@));
    true
}

#[requires(byte@ < 128)]
#[ensures((^output)@.to_bytes() == output@.to_bytes().push_back(byte))]
fn append_byte(output: &mut String, byte: u8) {
    output.push(byte as char);
}

#[logic(opaque)]
#[ensures(result)]
#[ensures(prefix.push_back(a).push_back(b).push_back(c)
    == prefix.concat(Seq::singleton(a).push_back(b).push_back(c)))]
fn concat_triplet(prefix: Seq<u8>, a: u8, b: u8, c: u8) -> bool {
    let suffix = Seq::singleton(a).push_back(b).push_back(c);
    proof_assert!(prefix.push_back(a).push_back(b).push_back(c).ext_eq(prefix.concat(suffix)));
    true
}

#[ensures((^output)@.to_bytes() == output@.to_bytes().concat(encoded_bytes(data@)))]
fn append_encoding(data: &[u8], output: &mut String) {
    let mut i = 0;
    let start = snapshot!(output@.to_bytes());
    #[invariant(i@ <= data@.len())]
    #[invariant(output@.to_bytes() == (*start).concat(encoded_bytes(data@.subsequence(0, i@))))]
    while i < data.len() {
        let b = data[i];
        let before = snapshot!(output@.to_bytes());
        proof_assert!(encoding_step(data@, i@));
        if is_safe(b) {
            append_byte(output, b);
            proof_assert!(output@.to_bytes().ext_eq((*before).concat(escape(b))));
        } else {
            let high = hex_digit(b / 16);
            let low = hex_digit(b % 16);
            append_byte(output, b'%');
            append_byte(output, high);
            append_byte(output, low);
            proof_assert!(escape(b) == Seq::singleton(37u8).push_back(high).push_back(low));
            proof_assert!(concat_triplet(*before, 37u8, high, low));
            proof_assert!(output@.to_bytes() == (*before).concat(escape(b)));
        }
        proof_assert!({
            (*start).concat_assoc(encoded_bytes(data@.subsequence(0, i@)), escape(b));
            true
        });
        i += 1;
    }
    proof_assert!(data@.subsequence(0, i@).ext_eq(data@));
}

/// Percent-encode UTF-8 input using uppercase hexadecimal escapes.
#[ensures(cow_encoding(result, data@.to_bytes()))]
pub fn encode(data: &str) -> Cow<'_, str> {
    encode_binary(data.as_bytes())
}

/// Percent-encode every byte except ASCII alphanumerics and `-._~`.
#[ensures(cow_encoding(result, data@))]
pub fn encode_binary(data: &[u8]) -> Cow<'_, str> {
    if unchanged(data) {
        // All unescaped bytes are ASCII.
        Cow::Borrowed(unsafe { std::str::from_utf8_unchecked(data) })
    } else {
        let mut output = String::new();
        append_encoding(data, &mut output);
        proof_assert!({
            encoded_bytes(data@).concat_empty();
            true
        });
        Cow::Owned(output)
    }
}

/// A value to percent-encode on demand.
#[cfg_attr(not(creusot), derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd))]
#[repr(transparent)]
pub struct Encoded<Str>(pub Str);

impl<Str: AsRef<[u8]>> Encoded<Str> {
    #[ensures(result.0 == string)]
    pub fn new(string: Str) -> Self {
        Self(string)
    }

    #[requires(<Str as AsRef<[u8]>>::as_ref.precondition((&self.0,)))]
    #[ensures(exists<data: &[u8]>
        <Str as AsRef<[u8]>>::as_ref.postcondition((&self.0,), data)
        && cow_encoding(result, data@))]
    pub fn to_str(&self) -> Cow<'_, str> {
        encode_binary(self.0.as_ref())
    }

    #[allow(clippy::inherent_to_string_shadow_display)]
    #[requires(<Str as AsRef<[u8]>>::as_ref.precondition((&self.0,)))]
    #[ensures(exists<data: &[u8]>
        <Str as AsRef<[u8]>>::as_ref.postcondition((&self.0,), data)
        && result@.to_bytes() == encoded_bytes(data@))]
    pub fn to_string(&self) -> String {
        match self.to_str() {
            Cow::Borrowed(s) => s.to_owned(),
            Cow::Owned(s) => s,
        }
    }

    #[requires(<Str as AsRef<[u8]>>::as_ref.precondition((&self.0,)))]
    #[ensures(exists<data: &[u8]>
        <Str as AsRef<[u8]>>::as_ref.postcondition((&self.0,), data)
        && (^string)@.to_bytes() == string@.to_bytes().concat(encoded_bytes(data@)))]
    pub fn append_to(&self, string: &mut String) {
        append_encoding(self.0.as_ref(), string);
    }
}

impl<'a> Encoded<&'a str> {
    #[ensures(result.0 == string)]
    pub fn str(string: &'a str) -> Self {
        Self(string)
    }
}


#[cfg(creusot)]
#[ensures(cow_encoding(result, wrapper.0@.to_bytes()))]
pub fn observe_str_encoding<'a>(wrapper: &'a Encoded<&str>) -> Cow<'a, str> {
    wrapper.to_str()
}

#[cfg(creusot)]
#[ensures(result@.to_bytes() == encoded_bytes(s@.to_bytes()))]
pub fn observe_owned_encoding(s: &str) -> String {
    Encoded::str(s).to_string()
}
