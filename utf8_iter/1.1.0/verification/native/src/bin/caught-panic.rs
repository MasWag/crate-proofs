use std::panic::{catch_unwind, AssertUnwindSafe};
use utf8_iter::{CharIndicesWithHandler, Utf8CharIndicesWithHandler, Utf8Handler};
use utf_types::utf8::{Ascii, FourByteSequence, ThreeByteSequence, TwoByteSequence};

struct RejectA;

impl Utf8Handler for RejectA {
    type Output = char;

    fn single_byte(&self, ascii: Ascii) -> char {
        let ch = ascii.to_char();
        assert_ne!(ch, 'a', "rejected by the handler");
        ch
    }

    fn two_byte(&self, sequence: TwoByteSequence) -> char {
        sequence.to_char()
    }

    fn three_byte(&self, sequence: ThreeByteSequence) -> char {
        sequence.to_char()
    }

    fn four_byte(&self, sequence: FourByteSequence) -> char {
        sequence.to_char()
    }
}

fn main() {
    let mut bytes = Utf8CharIndicesWithHandler::new(b"ab", RejectA);
    assert!(catch_unwind(AssertUnwindSafe(|| bytes.next())).is_err());
    assert_eq!(bytes.as_slice(), b"b");
    assert_eq!(bytes.offset(), 0);
    let byte_result = bytes.next();
    println!("byte-slice next after caught panic = {byte_result:?}");

    let mut string = CharIndicesWithHandler::new("ab", RejectA);
    assert!(catch_unwind(AssertUnwindSafe(|| string.next())).is_err());
    assert_eq!(string.as_str(), "b");
    assert_eq!(string.offset(), 0);
    let str_result = string.next_back();
    println!("string next_back after caught panic = {str_result:?}");

    // The correct original byte index for 'b' in both cases is 1.
    assert_eq!(byte_result, Some((0, 'b')));
    assert_eq!(str_result, Some((0, 'b')));

    let mut control = CharIndicesWithHandler::new("ba", RejectA);
    assert!(catch_unwind(AssertUnwindSafe(|| control.next_back())).is_err());
    assert_eq!(control.as_str(), "b");
    assert_eq!(control.next(), Some((0, 'b')));
    assert_eq!(
        utf8_iter::Utf8CharIndices::new(b"ab").nth(1),
        Some((1, 'b'))
    );
}
