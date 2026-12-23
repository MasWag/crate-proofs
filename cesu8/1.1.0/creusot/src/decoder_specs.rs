use creusot_std::prelude::*;
#[cfg(creusot)]
use std::str::Utf8Error;

#[logic(open(crate))]
pub fn ordinary_utf8(bytes: Seq<u8>) -> bool {
    pearlite! { exists<chars: Seq<char>> chars.to_bytes() == bytes }
}

#[logic(open(crate))]
pub fn borrowed_bytes(conversion: Result<std::borrow::Cow<str>, super::Cesu8DecodingError>,
                      bytes: Seq<u8>) -> bool {
    pearlite! {
        match conversion {
            Ok(std::borrow::Cow::Borrowed(text)) => text@.to_bytes() == bytes,
            _ => false,
        }
    }
}

extern_spec! {
    impl str {
        #[check(ghost)]
        #[ensures(result@ == self@.to_bytes())]
        fn as_bytes(&self) -> &[u8];
    }

    mod core {
        mod str {
            #[ensures(match result {
                Ok(text) => text@.to_bytes() == bytes@,
                Err(_) => !ordinary_utf8(bytes@),
            })]
            fn from_utf8(bytes: &[u8]) -> Result<&str, Utf8Error>;
        }
    }
}

#[logic(open(crate))]
pub fn supplementary(second: Int, third: Int, fifth: Int, sixth: Int) -> Int {
    pearlite! { 0x10000 + ((second - 160) * 64 + third - 128) * 1024
                      + (fifth - 176) * 64 + sixth - 128 }
}

use creusot_std::std::slice::SliceExt;
use creusot_std::std::iter::IteratorSpec;
use std::slice::Iter;

// This wrapper makes the reference-valued iterator contract available on bytes.
#[ensures(match result {
    None => iter@@.len() == 0 && (^iter)@@ == iter@@,
    Some(byte) => iter@@.len() > 0 && byte == iter@@[0] && (^iter)@@ == iter@@.tail(),
})]
pub(crate) fn next_byte(iter: &mut Iter<'_, u8>) -> Option<u8> {
    let before = snapshot! { *iter };
    match iter.next() {
        None => None,
        Some(byte) => {
            proof_assert! {
                let left = before@.to_ref_seq();
                let right = iter@.to_ref_seq();
                left == right.push_front(byte)
            };
            proof_assert! {
                let left = before@@;
                let right = iter@@;
                left.len() == right.len() + 1 &&
                left[0] == *byte &&
                forall<i: Int> 0 <= i && i < right.len() ==> left[i + 1] == right[i]
            };
            proof_assert! { iter@@.ext_eq(before@@.tail()) };
            Some(*byte)
        }
    }
}

#[logic(open(crate))]
pub(crate) fn java_variant(variant: super::Variant) -> bool {
    pearlite! { match variant { super::Variant::Java => true, super::Variant::Standard => false } }
}

#[logic(open(crate))]
pub(crate) fn continuation(byte: Int) -> bool {
    pearlite! { 128 <= byte && byte <= 191 }
}

#[logic(open(crate))]
pub(crate) fn step(bytes: Seq<u8>, java: bool) -> Option<(Int, Int)> {
    pearlite! {
        let first = bytes[0]@;
        let second = bytes[1]@;
        let third = bytes[2]@;
        let fifth = bytes[4]@;
        let sixth = bytes[5]@;
        if bytes.len() == 0 || java && first == 0 {
            None
        } else if first < 128 {
            Some((1, first))
        } else if first == 192 && java {
            if bytes.len() >= 2 && second == 128 { Some((2, 0)) } else { None }
        } else if bytes.len() < 2 || !continuation(second) {
            None
        } else if 194 <= first && first <= 223 {
            Some((2, (first - 192) * 64 + second - 128))
        } else if bytes.len() < 3 || !continuation(third) {
            None
        } else if first == 224 && second >= 160 ||
                  225 <= first && first <= 236 ||
                  first == 237 && second < 160 ||
                  238 <= first && first <= 239 {
            Some((3, (first - 224) * 4096 + (second - 128) * 64 + third - 128))
        } else if first == 237 && 160 <= second && second <= 175 &&
                  bytes.len() >= 6 && bytes[3]@ == 237 && 176 <= fifth && fifth <= 191 &&
                  continuation(sixth) {
            Some((6, supplementary(second, third, fifth, sixth)))
        } else {
            None
        }
    }
}

#[logic(open(crate))]
pub(crate) fn scalar(n: Int) -> bool {
    pearlite! { 0 <= n && n <= 0x10FFFF && !(0xD800 <= n && n < 0xE000) }
}

#[logic]
#[builtin("creusot.prelude.Char.of_int")]
pub(crate) fn scalar_char(_n: Int) -> char {
    dead
}

#[logic]
#[requires(scalar(n))]
#[ensures(scalar_char(n)@ == n)]
pub(crate) fn scalar_char_value(n: Int) {}

#[logic(open(crate))]
pub(crate) fn token_observation(
    input: Seq<u8>,
    rest: Seq<u8>,
    initial: Seq<u8>,
    output: Seq<u8>,
    java: bool,
    success: bool,
) -> bool {
    pearlite! {
        match step(input, java) {
            None => !success,
            Some((len, n)) => success && 0 < len && len <= input.len() && scalar(n) &&
                rest == input.subsequence(len, input.len()) &&
                output == initial.concat(scalar_char(n).to_utf8()),
        }
    }
}

use creusot_std::std::char::CharExt;

#[logic(open(crate))]
pub(crate) fn prepend(prefix: Seq<char>, suffix: Option<Seq<char>>) -> Option<Seq<char>> {
    pearlite! { match suffix { Some(chars) => Some(prefix.concat(chars)), None => None } }
}

#[logic]
#[ensures(prepend(prefix.push_back(c), suffix) ==
    prepend(prefix, match suffix { Some(chars) => Some(chars.push_front(c)), None => None }))]
pub(crate) fn prepend_cons(prefix: Seq<char>, c: char, suffix: Option<Seq<char>>) {
    pearlite! {
        match suffix {
            Some(chars) => {
            let single = Seq::singleton(c);
            proof_assert!(prefix.push_back(c) == prefix.concat(single));
            proof_assert!(chars.push_front(c) == single.concat(chars));
            prefix.concat_assoc(single, chars);
            }
            None => (),
        }
    }
}

#[logic]
#[ensures(prefix.push_back(c).to_bytes() == prefix.to_bytes().concat(c.to_utf8()))]
pub(crate) fn append_scalar(prefix: Seq<char>, c: char) {
    pearlite! { prefix.flat_map_push_back(c, |part: char| part.to_utf8()) }
}

#[logic(open(crate))]
pub(crate) fn decode_result(
    conversion: Result<std::borrow::Cow<str>, super::Cesu8DecodingError>,
    bytes: Seq<u8>,
    java: bool,
) -> bool {
    pearlite! {
        if ordinary_utf8(bytes) {
            borrowed_bytes(conversion, bytes)
        } else {
            match conversion {
                Ok(std::borrow::Cow::Owned(text)) =>
                    super::encode_model::encode_chars(text@, java) == bytes,
                Err(_) => !(exists<chars: Seq<char>> super::encode_model::encode_chars(chars, java) == bytes),
                _ => false,
            }
        }
    }
}

// Translate Vec::extend's completed cloned-iterator observation to byte equality.
#[ensures((^decoded)@ == decoded@.concat(bytes@))]
pub(crate) fn extend_bytes(decoded: &mut Vec<u8>, bytes: &[u8]) {
    decoded.extend(bytes.iter().cloned());
}

#[logic]
#[requires(0 <= offset && offset < input.len())]
#[requires(pending == input.subsequence(offset, input.len()))]
#[ensures(pending[0] == input[offset] &&
    pending.tail() == input.subsequence(offset + 1, input.len()))]
pub(crate) fn advance_suffix(input: Seq<u8>, offset: Int, pending: Seq<u8>) {
    pearlite! {
        let tail = pending.tail();
        let suffix = input.subsequence(offset + 1, input.len());
        proof_assert!(tail.ext_eq(suffix));
    }
}

#[logic]
#[ensures(rest == rest.push_front(first).subsequence(1, rest.len() + 1))]
pub(crate) fn first_suffix(rest: Seq<u8>, first: u8) {
    pearlite! { proof_assert!(rest.ext_eq(rest.push_front(first).subsequence(1, rest.len() + 1))) }
}

#[logic]
#[requires(byte@ < 128)]
#[ensures(Seq::singleton(byte) == scalar_char(byte@).to_utf8())]
pub(crate) fn ascii_output(byte: u8) {
    pearlite! {
        scalar_char_value(byte@);
        super::encode_model::standard_utf8_layout(scalar_char(byte@));
        proof_assert!(Seq::singleton(byte).ext_eq(scalar_char(byte@).to_utf8()));
    }
}

#[logic]
#[requires(194 <= first@ && first@ <= 223 && continuation(second@))]
#[requires(output.len() == 2 && output[0] == first && output[1] == second)]
#[ensures(output == scalar_char((first@ - 192) * 64 + second@ - 128).to_utf8())]
pub(crate) fn two_byte_output(first: u8, second: u8, output: Seq<u8>) {
    pearlite! {
        let n = (first@ - 192) * 64 + second@ - 128;
        proof_assert!(128 <= n && n <= 2047);
        scalar_char_value(n);
        let c = scalar_char(n);
        super::encode_model::standard_utf8_layout(c);
        proof_assert!(n / 64 == first@ - 192 && n % 64 == second@ - 128);
        proof_assert!(output.ext_eq(c.to_utf8()));
    }
}

#[logic(open(crate))]
pub(crate) fn ordinary_three(first: Int, second: Int) -> bool {
    pearlite! {
        first == 224 && second >= 160 ||
        225 <= first && first <= 236 ||
        first == 237 && second < 160 ||
        238 <= first && first <= 239
    }
}

#[logic]
#[requires(ordinary_three(first@, second@) && continuation(second@) && continuation(third@))]
#[requires(output.len() == 3 && output[0] == first && output[1] == second && output[2] == third)]
#[ensures(output == scalar_char((first@ - 224) * 4096 + (second@ - 128) * 64 + third@ - 128).to_utf8())]
pub(crate) fn three_byte_output(first: u8, second: u8, third: u8, output: Seq<u8>) {
    pearlite! {
        let n = (first@ - 224) * 4096 + (second@ - 128) * 64 + third@ - 128;
        proof_assert!(2048 <= n && n <= 65535 && !(0xD800 <= n && n < 0xE000));
        scalar_char_value(n);
        let c = scalar_char(n);
        super::encode_model::standard_utf8_layout(c);
        proof_assert!(n / 4096 == first@ - 224 && (n / 64) % 64 == second@ - 128 &&
            n % 64 == third@ - 128);
        proof_assert!(output.ext_eq(c.to_utf8()));
    }
}

#[logic]
#[requires(0x10000 <= n && n <= 0x10FFFF)]
#[requires(output.len() == 4 &&
    output[0]@ == 240 + n / 262144 &&
    output[1]@ == 128 + (n / 4096) % 64 &&
    output[2]@ == 128 + (n / 64) % 64 &&
    output[3]@ == 128 + n % 64)]
#[ensures(output == scalar_char(n).to_utf8())]
pub(crate) fn supplementary_output(n: Int, output: Seq<u8>) {
    pearlite! {
        scalar_char_value(n);
        super::encode_model::standard_utf8_layout(scalar_char(n));
        proof_assert!(output.ext_eq(scalar_char(n).to_utf8()));
    }
}

#[bitwise_proof]
#[ensures(result == continuation(byte@))]
pub(crate) fn continuation_byte(byte: u8) -> bool {
    byte & !super::CONT_MASK == super::TAG_CONT_U8
}

#[logic]
#[requires(byte@ < 128)]
#[ensures(prefix.push_back(byte) == prefix.concat(scalar_char(byte@).to_utf8()))]
pub(crate) fn append_ascii(prefix: Seq<u8>, byte: u8) {
    pearlite! {
        ascii_output(byte);
        proof_assert!(prefix.push_back(byte).ext_eq(prefix.concat(Seq::singleton(byte))));
    }
}

#[logic]
#[ensures(prepend(Seq::empty(), suffix) == suffix)]
pub(crate) fn prepend_empty(suffix: Option<Seq<char>>) {
    pearlite! {
        match suffix {
            Some(chars) => proof_assert!(Seq::empty().concat(chars).ext_eq(chars)),
            None => (),
        }
    }
}

#[logic]
#[ensures(prepend(prefix, Some(Seq::empty())) == Some(prefix))]
pub(crate) fn prepend_end(prefix: Seq<char>) {
    pearlite! { proof_assert!(prefix.concat(Seq::empty()).ext_eq(prefix)) }
}
