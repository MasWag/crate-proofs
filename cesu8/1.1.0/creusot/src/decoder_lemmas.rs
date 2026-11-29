use creusot_std::prelude::*;
use creusot_std::std::char::CharExt;

use super::decoder_specs::{scalar, scalar_char, scalar_char_value, step, supplementary};
use super::encode_model::{encode_chars, encode_token, split_encoding, standard_utf8_layout};

#[logic]
#[ensures(step(encode_token(c, java).concat(rest), java) ==
    Some((encode_token(c, java).len(), c@)))]
pub(crate) fn step_canonical(c: char, rest: Seq<u8>, java: bool) {
    pearlite! {
        standard_utf8_layout(c);
        let token = encode_token(c, java);
        let input = token.concat(rest);
        let n = c@;
        proof_assert!(scalar(n));
        if java && n == 0 {
            proof_assert!(token.len() == 2 && input[0]@ == 192 && input[1]@ == 128);
        } else if n <= 127 {
            proof_assert!(token.len() == 1 && input[0]@ == n);
        } else if n <= 2047 {
            proof_assert!(token.len() == 2 && input[0]@ == 192 + n / 64 &&
                input[1]@ == 128 + n % 64);
        } else if n <= 65535 {
            proof_assert!(token.len() == 3 && input[0]@ == 224 + n / 4096 &&
                input[1]@ == 128 + (n / 64) % 64 && input[2]@ == 128 + n % 64);
        } else {
            let high = (n - 65536) / 1024;
            let low = (n - 65536) % 1024;
            proof_assert!(0 <= high && high <= 1023 && 0 <= low && low <= 1023);
            proof_assert!(token.len() == 6 && input[0]@ == 237 &&
                input[1]@ == 160 + high / 64 && input[2]@ == 128 + high % 64 &&
                input[3]@ == 237 &&
                input[4]@ == 176 + low / 64 && input[5]@ == 128 + low % 64);
            proof_assert!(supplementary(input[1]@, input[2]@, input[4]@, input[5]@) == n);
        }
    }
}

#[logic]
#[requires(step(input, java) == Some((width, value)))]
#[ensures(0 < width && width <= input.len() && scalar(value))]
pub(crate) fn step_bounds(input: Seq<u8>, java: bool, width: Int, value: Int) {}

#[logic]
#[requires(step(input, java) == Some((width, value)))]
#[ensures(input.subsequence(0, width) == encode_token(scalar_char(value), java))]
pub(crate) fn step_sound(input: Seq<u8>, java: bool, width: Int, value: Int) {
    pearlite! {
        step_bounds(input, java, width, value);
        scalar_char_value(value);
        let c = scalar_char(value);
        standard_utf8_layout(c);
        let token = encode_token(c, java);
        let consumed = input.subsequence(0, width);
        if width == 1 {
            proof_assert!(token.len() == 1 && input[0] == token[0]);
        } else if width == 2 {
            proof_assert!(token.len() == 2 && input[0] == token[0] && input[1] == token[1]);
        } else if width == 3 {
            proof_assert!(token.len() == 3 &&
                input[0] == token[0] && input[1] == token[1] && input[2] == token[2]);
        } else {
            let high = (input[1]@ - 160) * 64 + input[2]@ - 128;
            let low = (input[4]@ - 176) * 64 + input[5]@ - 128;
            proof_assert!(width == 6 && 65536 < value + 1 && 0 <= high && high <= 1023 &&
                0 <= low && low <= 1023 && value == 65536 + 1024 * high + low);
            proof_assert!(high == (value - 65536) / 1024 && low == (value - 65536) % 1024);
            proof_assert!(token.len() == 6 && input[0] == token[0] &&
                input[1] == token[1] && input[2] == token[2] &&
                input[3] == token[3] && input[4] == token[4] && input[5] == token[5]);
        };
        proof_assert!(forall<i: Int> #[trigger(consumed[i])] 0 <= i && i < width ==>
            consumed[i] == input[i]);
        proof_assert!(forall<i: Int> #[trigger(consumed[i])] 0 <= i && i < width ==>
            consumed[i] == token[i]);
        proof_assert!(consumed.ext_eq(token));
    }
}

#[logic(open(crate))]
#[variant(bytes.len())]
pub(crate) fn fallback(bytes: Seq<u8>, java: bool) -> Option<Seq<char>> {
    pearlite! {
        if bytes.len() == 0 {
            Some(Seq::empty())
        } else {
            match step(bytes, java) {
                Some((width, value)) => if 0 < width && width <= bytes.len() {
                    let rest = bytes.subsequence(width, bytes.len());
                    match fallback(rest, java) {
                        Some(chars) => Some(chars.push_front(scalar_char(value))),
                        None => None,
                    }
                } else {
                    None
                },
                _ => None,
            }
        }
    }
}

#[logic]
#[requires(step(bytes, java) == Some((width, value)))]
#[ensures(fallback(bytes, java) ==
    match fallback(bytes.subsequence(width, bytes.len()), java) {
        Some(chars) => Some(chars.push_front(scalar_char(value))),
        None => None,
    })]
pub(crate) fn fallback_step(bytes: Seq<u8>, java: bool, width: Int, value: Int) {
    pearlite! { step_bounds(bytes, java, width, value) }
}

#[logic]
#[requires(chars.len() > 0)]
#[ensures(chars == chars.tail().push_front(chars[0]))]
fn char_head_tail(chars: Seq<char>) {}

#[logic]
#[ensures(tail.push_front(head)[0] == head && tail.push_front(head).tail() == tail)]
fn char_cons(head: char, tail: Seq<char>) {}

#[logic]
#[requires(0 <= width && width <= bytes.len())]
#[ensures(bytes == bytes.subsequence(0, width).concat(bytes.subsequence(width, bytes.len())))]
fn join_byte_subsequences(bytes: Seq<u8>, width: Int) {
    pearlite! {
        let prefix = bytes.subsequence(0, width);
        let rest = bytes.subsequence(width, bytes.len());
        let combined = prefix.concat(rest);
        proof_assert!(combined.len() == bytes.len());
        proof_assert!(forall<i: Int> 0 <= i && i < width ==> combined[i] == bytes[i]);
        proof_assert!(forall<i: Int> width <= i && i < bytes.len() ==> combined[i] == bytes[i]);
        proof_assert!(bytes.ext_eq(combined));
    }
}

#[logic]
#[variant(chars.len())]
#[ensures(fallback(encode_chars(chars, java), java) == Some(chars))]
pub(crate) fn fallback_canonical(chars: Seq<char>, java: bool) {
    pearlite! {
        if chars.len() != 0 {
            char_head_tail(chars);
            split_encoding(chars, java);
            let c = chars[0];
            let tail = chars.tail();
            let token = encode_token(c, java);
            let rest = encode_chars(tail, java);
            let bytes = token.concat(rest);
            step_canonical(c, rest, java);
            proof_assert!(scalar(c@));
            scalar_char_value(c@);
            proof_assert!(c == scalar_char(c@));
            proof_assert!(bytes.subsequence(0, bytes.len()).ext_eq(bytes));
            proof_assert!({
                super::encode_model::advance_bytes(bytes, 0, token, rest);
                bytes.subsequence(token.len(), bytes.len()) == rest
            });
            fallback_canonical(tail, java);
            fallback_step(bytes, java, token.len(), c@);
            proof_assert!(chars == tail.push_front(c));
        } else {
            proof_assert!(chars.ext_eq(Seq::empty()));
            let mapped = chars.map(|c: char| encode_token(c, java));
            proof_assert!(mapped.len() == 0);
            proof_assert!(encode_chars(chars, java) == mapped.flatten());
            proof_assert!(encode_chars(chars, java).len() == 0);
            proof_assert!(fallback(Seq::<u8>::empty(), java) == Some(Seq::<char>::empty()));
        }
    }
}

#[logic]
#[variant(bytes.len())]
#[ensures(match fallback(bytes, java) {
    Some(chars) => encode_chars(chars, java) == bytes && chars.to_bytes().len() <= bytes.len(),
    None => true,
})]
pub(crate) fn fallback_sound(bytes: Seq<u8>, java: bool) {
    pearlite! {
        match step(bytes, java) {
            Some((width, value)) => {
                step_bounds(bytes, java, width, value);
                let rest = bytes.subsequence(width, bytes.len());
                fallback_sound(rest, java);
                fallback_step(bytes, java, width, value);
                match fallback(rest, java) {
                    Some(tail) => {
                        step_sound(bytes, java, width, value);
                        let c = scalar_char(value);
                        let chars = tail.push_front(c);
                        char_cons(c, tail);
                        proof_assert!(chars[0] == c && chars.tail() == tail);
                        split_encoding(chars, java);
                        proof_assert!(c.to_utf8().len() <= width);
                        join_byte_subsequences(bytes, width);
                    }
                    None => (),
                }
            }
            None => (),
        }
    }
}

#[logic]
#[ensures(match fallback(bytes, java) {
    None => !(exists<chars: Seq<char>> encode_chars(chars, java) == bytes),
    Some(chars) => encode_chars(chars, java) == bytes && chars.to_bytes().len() <= bytes.len(),
})]
pub(crate) fn fallback_witness(bytes: Seq<u8>, java: bool) {
    pearlite! {
        match fallback(bytes, java) {
            Some(_) => fallback_sound(bytes, java),
            None => if (exists<chars: Seq<char>> encode_chars(chars, java) == bytes) {
                let chars = creusot_std::logic::such_that(|chars: Seq<char>| encode_chars(chars, java) == bytes);
                fallback_canonical(chars, java);
            },
        }
    }
}

#[logic(open(crate))]
fn excludes_cesu8_markers(bytes: Seq<u8>) -> bool {
    pearlite! {
        forall<i: Int> #[trigger(bytes[i])]
            0 <= i && i < bytes.len() ==> bytes[i]@ != 192 &&
            (i + 1 < bytes.len() && bytes[i]@ == 237 ==> bytes[i + 1]@ < 160)
    }
}

#[logic]
#[ensures(excludes_cesu8_markers(c.to_utf8()))]
#[ensures(c.to_utf8().len() > 0 && c.to_utf8()[c.to_utf8().len() - 1]@ != 237)]
fn scalar_excludes_markers(c: char) {
    pearlite! {
        standard_utf8_layout(c);
        let bytes = c.to_utf8();
        if c@ <= 127 {
            proof_assert!(bytes.len() == 1 && bytes[0]@ < 128);
        } else if c@ <= 2047 {
            proof_assert!(bytes.len() == 2 && 194 <= bytes[0]@ && bytes[0]@ <= 223 &&
                128 <= bytes[1]@ && bytes[1]@ <= 191);
        } else if c@ <= 65535 {
            proof_assert!(bytes.len() == 3 && 224 <= bytes[0]@ && bytes[0]@ <= 239 &&
                128 <= bytes[1]@ && bytes[1]@ <= 191 && 128 <= bytes[2]@ && bytes[2]@ <= 191);
            if bytes[0]@ == 237 {
                proof_assert!(53248 <= c@ && c@ < 57344);
                proof_assert!(c@ < 55296 && bytes[1]@ < 160);
            }
        } else {
            proof_assert!(bytes.len() == 4 && 240 <= bytes[0]@ && bytes[0]@ <= 244 &&
                128 <= bytes[1]@ && bytes[1]@ <= 191 && 128 <= bytes[2]@ &&
                bytes[2]@ <= 191 && 128 <= bytes[3]@ && bytes[3]@ <= 191);
        }
    }
}

#[logic]
#[requires(excludes_cesu8_markers(prefix) && excludes_cesu8_markers(suffix))]
#[requires(prefix.len() == 0 || prefix[prefix.len() - 1]@ != 237)]
#[ensures(excludes_cesu8_markers(prefix.concat(suffix)))]
fn excludes_markers_concat(prefix: Seq<u8>, suffix: Seq<u8>) {
    pearlite! {
        let bytes = prefix.concat(suffix);
        proof_assert!(forall<i: Int> #[trigger(bytes[i])]
            0 <= i && i < bytes.len() ==> if i < prefix.len() {
                bytes[i] == prefix[i] && (i + 1 < prefix.len() ==> bytes[i + 1] == prefix[i + 1])
            } else {
                bytes[i] == suffix[i - prefix.len()] &&
                (i + 1 < bytes.len() ==> bytes[i + 1] == suffix[i + 1 - prefix.len()])
            });
    }
}

#[logic]
#[variant(chars.len())]
#[ensures(excludes_cesu8_markers(chars.to_bytes()))]
fn utf8_excludes_markers(chars: Seq<char>) {
    pearlite! {
        if chars.len() > 0 {
            split_encoding(chars, false);
            let c = chars[0];
            let rest = chars.tail();
            scalar_excludes_markers(c);
            utf8_excludes_markers(rest);
            excludes_markers_concat(c.to_utf8(), rest.to_bytes());
        }
    }
}

#[logic]
#[requires(excludes_cesu8_markers(prefix.concat(suffix)))]
#[ensures(excludes_cesu8_markers(prefix) && excludes_cesu8_markers(suffix))]
fn excludes_markers_split(prefix: Seq<u8>, suffix: Seq<u8>) {
    pearlite! {
        let bytes = prefix.concat(suffix);
        proof_assert!(forall<i: Int> #[trigger(prefix[i])]
            0 <= i && i < prefix.len() ==> bytes[i] == prefix[i] &&
                (i + 1 < prefix.len() ==> bytes[i + 1] == prefix[i + 1]));
        proof_assert!(forall<i: Int> #[trigger(suffix[i])]
            0 <= i && i < suffix.len() ==> bytes[prefix.len() + i] == suffix[i] &&
                (i + 1 < suffix.len() ==> bytes[prefix.len() + i + 1] == suffix[i + 1]));
    }
}

#[logic]
#[requires(excludes_cesu8_markers(encode_token(c, java)))]
#[ensures(c@ <= 65535 && (!java || c@ != 0))]
fn token_excludes_markers(c: char, java: bool) {
    pearlite! {
        let token = encode_token(c, java);
        if java && c@ == 0 {
            proof_assert!(token.len() == 2 && token[0]@ == 192);
        } else if c@ > 65535 {
            let high = (c@ - 65536) / 1024;
            proof_assert!(0 <= high && high <= 1023);
            proof_assert!(token.len() == 6 && token[0]@ == 237 && 160 <= token[1]@);
        }
    }
}

#[logic]
#[variant(chars.len())]
#[requires(excludes_cesu8_markers(encode_chars(chars, java)))]
#[ensures(super::encode_model::compatible_scalars(chars, java))]
fn encoding_excludes_markers(chars: Seq<char>, java: bool) {
    pearlite! {
        if chars.len() > 0 {
            split_encoding(chars, java);
            let c = chars[0];
            let rest = chars.tail();
            excludes_markers_split(encode_token(c, java), encode_chars(rest, java));
            token_excludes_markers(c, java);
            encoding_excludes_markers(rest, java);
            proof_assert!(chars == rest.push_front(c));
        }
    }
}

#[logic]
#[ensures(super::decoder_specs::ordinary_utf8(encode_chars(chars, java)) ==
    super::encode_model::compatible_scalars(chars, java))]
pub(crate) fn canonical_ownership(chars: Seq<char>, java: bool) {
    pearlite! {
        let bytes = encode_chars(chars, java);
        if super::decoder_specs::ordinary_utf8(bytes) {
            let decoded = creusot_std::logic::such_that(|decoded: Seq<char>| decoded.to_bytes() == bytes);
            utf8_excludes_markers(decoded);
            encoding_excludes_markers(chars, java);
        }
        if super::encode_model::compatible_scalars(chars, java) {
            super::encode_model::compatible_encoding(chars, java);
            proof_assert!(exists<decoded: Seq<char>> decoded.to_bytes() == bytes);
        }
    }
}
