use creusot_std::prelude::*;

#[cfg(creusot)]
#[logic(open, inline)]
pub fn utf8_width(c: char) -> Int {
    pearlite! {
        if c@ < 128 {
            1
        } else if c@ < 2048 {
            2
        } else if c@ < 65536 {
            3
        } else {
            4
        }
    }
}

#[cfg(creusot)]
#[logic(open, inline)]
pub fn head_bytes(c: char, b: Seq<u8>) -> bool {
    pearlite! {
        let w = utf8_width(c);
        b.len() >= w
            && (w == 1 ==> b[0]@ == c@)
            && (w == 2 ==> 192 <= b[0]@ && b[0]@ < 224 && 128 <= b[1]@ && b[1]@ < 192
                && c@ == (b[0]@ - 192) * 64 + b[1]@ - 128)
            && (w == 3 ==> 224 <= b[0]@ && b[0]@ < 240 && 128 <= b[1]@ && b[1]@ < 192
                && 128 <= b[2]@ && b[2]@ < 192
                && c@ == (b[0]@ - 224) * 4096 + (b[1]@ - 128) * 64 + b[2]@ - 128)
            && (w == 4 ==> 240 <= b[0]@ && 128 <= b[1]@ && b[1]@ < 192
                && 128 <= b[2]@ && b[2]@ < 192 && 128 <= b[3]@ && b[3]@ < 192
                && c@ == (b[0]@ - 240) * 262144 + (b[1]@ - 128) * 4096
                    + (b[2]@ - 128) * 64 + b[3]@ - 128)
    }
}

// Standard-library contracts restricted to the first scalar of a valid str.
#[cfg(creusot)]
extern_spec! {
    impl str {
        #[check(ghost)]
        #[ensures(result@ == self@.to_bytes())]
        #[ensures(self@.len() <= result@.len())]
        #[ensures((result@.len() == 0) == (self@.len() == 0))]
        #[ensures(self@.len() > 0 ==> head_bytes(self@[0], result@))]
        fn as_bytes(&self) -> &[u8];

        #[check(ghost)]
        #[ensures(self@.len() > 0 && mid@ == utf8_width(self@[0]) ==>
            match result {
                Some((head, tail)) => head@.len() == 1 && head@[0] == self@[0]
                    && tail@ == self@.subsequence(1, self@.len()),
                None => false,
            })]
        fn split_at_checked(&self, mid: usize) -> Option<(&str, &str)>;
    }

    mod core {
        mod char {
            #[check(ghost)]
            #[ensures(forall<c: char> c@ == i@ ==> result == Some(c))]
            fn from_u32(i: u32) -> Option<char>;
        }
    }
}

#[check(terminates)]
#[ensures(match result {
    None => input@.len() == 0,
    Some((c, tail)) => input@.len() > 0 && c == input@[0]
        && tail@ == input@.subsequence(1, input@.len()),
})]
pub(crate) fn split_scalar(input: &str) -> Option<(char, &str)> {
    let bytes = input.as_bytes();
    if bytes.len() == 0 {
        return None;
    }

    let first = u32::from(bytes[0]);
    let (width, code) = if first < 128 {
        (1, first)
    } else if first < 224 {
        (2, (first - 192) * 64 + (u32::from(bytes[1]) - 128))
    } else if first < 240 {
        (
            3,
            (first - 224) * 4096 + (u32::from(bytes[1]) - 128) * 64 + (u32::from(bytes[2]) - 128),
        )
    } else {
        (
            4,
            (first - 240) * 262144
                + (u32::from(bytes[1]) - 128) * 4096
                + (u32::from(bytes[2]) - 128) * 64
                + (u32::from(bytes[3]) - 128),
        )
    };

    let scalar = core::char::from_u32(code).unwrap();
    let (_, tail) = input.split_at_checked(width).unwrap();
    Some((scalar, tail))
}

#[check(terminates)]
#[ensures(result@ == input@)]
pub(crate) fn scalars(input: &str) -> Vec<char> {
    let mut remaining = input;
    let mut result = Vec::new();
    #[invariant(result@.concat(remaining@) == input@)]
    #[variant(remaining@.len())]
    loop {
        match split_scalar(remaining) {
            Some((c, tail)) => {
                result.push(c);
                remaining = tail;
            }
            None => return result,
        }
    }
}

#[cfg(creusot)]
#[logic]
#[requires(0 <= i && i < input.len())]
#[requires(rest == input.subsequence(i, input.len()))]
#[requires(tail == rest.subsequence(1, rest.len()))]
#[ensures(tail == input.subsequence(i + 1, input.len()))]
pub(crate) fn advance(input: Seq<char>, i: Int, rest: Seq<char>, tail: Seq<char>) {
    proof_assert!(tail.ext_eq(input.subsequence(i + 1, input.len())));
}
