use creusot_std::prelude::{ensures, requires, logic, pearlite, proof_assert, trusted, variant, Int, Seq};
use creusot_std::std::char::CharExt;
use std::borrow::Cow;

// The installed standard-library model exposes char::to_utf8 as opaque.
// Supply only its ordinary UTF-8 byte layout on valid Rust char scalars.
#[logic(open(crate))]
pub(crate) fn utf8_layout(c: char) -> bool {
    pearlite! {
        let n = c@;
        let bytes = c.to_utf8();
        if n <= 127 {
            bytes.len() == 1 && bytes[0]@ == n
        } else if n <= 2047 {
            bytes.len() == 2 && bytes[0]@ == 192 + n / 64
                && bytes[1]@ == 128 + n % 64
        } else if n <= 65535 {
            bytes.len() == 3 && bytes[0]@ == 224 + n / 4096
                && bytes[1]@ == 128 + (n / 64) % 64
                && bytes[2]@ == 128 + n % 64
        } else {
            bytes.len() == 4 && bytes[0]@ == 240 + n / 262144
                && bytes[1]@ == 128 + (n / 4096) % 64
                && bytes[2]@ == 128 + (n / 64) % 64
                && bytes[3]@ == 128 + n % 64
        }
    }
}

#[trusted]
#[logic]
#[ensures(utf8_layout(c))]
pub(crate) fn standard_utf8_layout(c: char) {}

#[logic(open(crate))]
pub(crate) fn compatible_scalars(chars: Seq<char>, java: bool) -> bool {
    pearlite! {
        forall<i: Int> 0 <= i && i < chars.len() ==>
            chars[i]@ <= 65535 && (!java || chars[i]@ != 0)
    }
}

#[logic]
#[ensures(super::compatible_bytes(c.to_utf8(), java) ==
    (c@ <= 65535 && (!java || c@ != 0)))]
fn scalar_compatibility(c: char, java: bool) {
    standard_utf8_layout(c);
}

#[logic]
#[ensures(super::compatible_bytes(left.concat(right), java) ==
    (super::compatible_bytes(left, java) && super::compatible_bytes(right, java)))]
fn concat_compatibility(left: Seq<u8>, right: Seq<u8>, java: bool) {
    pearlite! {
        let whole = left.concat(right);
        proof_assert!(forall<i: Int> #[trigger(left[i])]
            0 <= i && i < left.len() ==> whole[i] == left[i]);
        proof_assert!(forall<i: Int> #[trigger(right[i])]
            0 <= i && i < right.len() ==> whole[left.len() + i] == right[i]);
        proof_assert!(forall<i: Int> #[trigger(whole[i])]
            0 <= i && i < whole.len() ==>
            whole[i] == if i < left.len() { left[i] } else { right[i - left.len()] });
        if super::compatible_bytes(whole, java) {
            proof_assert!(super::compatible_bytes(left, java));
            proof_assert!(super::compatible_bytes(right, java));
        }
        if super::compatible_bytes(left, java) && super::compatible_bytes(right, java) {
            proof_assert!(super::compatible_bytes(whole, java));
        }
    }
}

#[logic]
#[variant(chars.len())]
#[ensures(super::compatible_bytes(chars.to_bytes(), java) == compatible_scalars(chars, java))]
pub(crate) fn lift_compatibility(chars: Seq<char>, java: bool) {
    pearlite! {
        let _ = Seq::<char>::cons_flat_map::<u8>;
        if chars.len() > 0 {
            let c = chars[0];
            let tail = chars.tail();
            proof_assert! { chars == tail.cons(c) };
            tail.cons_flat_map(c, |part: char| part.to_utf8());
            scalar_compatibility(c, java);
            lift_compatibility(tail, java);
            concat_compatibility(c.to_utf8(), tail.to_bytes(), java);
        }
    }
}

#[logic(opaque)]
#[requires(0 <= n && n <= 255)]
#[ensures(result@ == n)]
#[variant(n)]
pub(crate) fn octet(n: Int) -> u8 {
    pearlite! { if n == 0 { 0u8 } else { octet(n - 1) + 1u8 } }
}

#[logic(open(crate))]
pub(crate) fn encode_token(c: char, java: bool) -> Seq<u8> {
    pearlite! {
        if java && c@ == 0 {
            seq![192u8, 128u8]
        } else if c@ <= 65535 {
            c.to_utf8()
        } else {
            let payload = c@ - 65536;
            let high = payload / 1024;
            let low = payload % 1024;
            seq![
                237u8, octet(160 + high / 64), octet(128 + high % 64),
                237u8, octet(176 + low / 64), octet(128 + low % 64)
            ]
        }
    }
}

#[logic(open(crate))]
pub(crate) fn encode_chars(chars: Seq<char>, java: bool) -> Seq<u8> {
    pearlite! { chars.flat_map(|c: char| encode_token(c, java)) }
}

#[logic]
#[requires(chars.len() > 0)]
#[ensures(utf8_layout(chars[0]))]
#[ensures(chars.to_bytes() == chars[0].to_utf8().concat(chars.tail().to_bytes()))]
#[ensures(encode_chars(chars, java) == encode_token(chars[0], java).concat(encode_chars(chars.tail(), java)))]
pub(crate) fn split_encoding(chars: Seq<char>, java: bool) {
    pearlite! {
        let c = chars[0];
        let tail = chars.tail();
        proof_assert!(chars == tail.cons(c));
        tail.cons_flat_map(c, |x: char| x.to_utf8());
        tail.cons_flat_map(c, |x: char| encode_token(x, java));
        standard_utf8_layout(c);
    }
}

#[logic]
#[variant(chars.len())]
#[requires(compatible_scalars(chars, java))]
#[ensures(encode_chars(chars, java) == chars.to_bytes())]
pub(crate) fn compatible_encoding(chars: Seq<char>, java: bool) {
    pearlite! {
        if chars.len() != 0 {
            split_encoding(chars, java);
            let tail = chars.tail();
            proof_assert!(compatible_scalars(tail, java));
            compatible_encoding(tail, java);
        }
    }
}

#[logic(open(crate))]
pub(crate) fn output(value: Cow<'_, [u8]>, chars: Seq<char>, java: bool) -> bool {
    pearlite! {
        let expected = encode_chars(chars, java);
        match value {
            Cow::Borrowed(bytes) => compatible_scalars(chars, java) && bytes@ == expected,
            Cow::Owned(bytes) => !compatible_scalars(chars, java) && bytes@ == expected,
        }
    }
}

#[logic]
#[requires(0 <= i && i <= bytes.len())]
#[requires(bytes.subsequence(i, bytes.len()) == head.concat(tail))]
#[ensures(i + head.len() <= bytes.len())]
#[ensures(bytes.subsequence(i, i + head.len()) == head)]
#[ensures(bytes.subsequence(i + head.len(), bytes.len()) == tail)]
pub(crate) fn advance_bytes(bytes: Seq<u8>, i: Int, head: Seq<u8>, tail: Seq<u8>) {
    pearlite! {
        proof_assert!(forall<j: Int> 0 <= j && j < head.len() ==> bytes[i + j] == head[j]);
        proof_assert!(forall<j: Int> 0 <= j && j < tail.len() ==>
            bytes[i + head.len() + j] == tail[j]);
    }
}


#[logic]
#[requires(0 <= n && n <= isize::MAX@)]
#[ensures(n + n <= usize::MAX@ && (n + n) / 4 == n / 2)]
pub(crate) fn capacity_identity(n: Int) {}
