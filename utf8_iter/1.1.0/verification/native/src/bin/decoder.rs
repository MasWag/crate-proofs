use std::collections::VecDeque;
use std::fmt::Debug;
use std::iter::FusedIterator;
use std::str::from_utf8;
use utf8_iter::{
    CharIndicesWithHandler, CharsWithHandler, ErrorReportingUtf8CharIndices,
    ErrorReportingUtf8Chars, Utf8CharIndicesWithHandler, Utf8CharsEx, Utf8CharsWithHandler,
    Utf8Handler,
};
use utf_types::utf8::{
    Ascii, FourByteSequence, LeadForMultiByte, ThreeByteSequence, TwoByteSequence,
};

#[derive(Clone, Copy)]
struct Tagged;

impl Utf8Handler for Tagged {
    type Output = (usize, char);

    fn single_byte(&self, ascii: Ascii) -> Self::Output {
        (1, ascii.to_char())
    }

    fn two_byte(&self, sequence: TwoByteSequence) -> Self::Output {
        (2, sequence.to_char())
    }

    fn three_byte(&self, sequence: ThreeByteSequence) -> Self::Output {
        (3, sequence.to_char())
    }

    fn four_byte(&self, sequence: FourByteSequence) -> Self::Output {
        (4, sequence.to_char())
    }

    fn error(&self) -> Self::Output {
        (0, char::REPLACEMENT_CHARACTER)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Span {
    start: usize,
    end: usize,
    scalar: Option<char>,
}

fn standard_spans(bytes: &[u8]) -> Vec<Span> {
    let mut spans = Vec::new();
    let mut start = 0;
    while start < bytes.len() {
        let (valid, error) = match from_utf8(&bytes[start..]) {
            Ok(valid) => (valid, None),
            Err(error) => {
                let valid_end = start + error.valid_up_to();
                let valid = from_utf8(&bytes[start..valid_end]).unwrap();
                let width = error.error_len().unwrap_or(bytes.len() - valid_end);
                (valid, Some(width))
            }
        };
        for scalar in valid.chars() {
            let end = start + scalar.len_utf8();
            spans.push(Span {
                start,
                end,
                scalar: Some(scalar),
            });
            start = end;
        }
        if let Some(width) = error {
            let end = start + width;
            spans.push(Span {
                start,
                end,
                scalar: None,
            });
            start = end;
        }
    }
    spans
}

// RFC 3629 scalar grammar. A reverse error consumes a maximal proper suffix
// which could be extended to a scalar sequence, or a single ill-formed byte.
fn classify_prefix(prefix: &[u8]) -> Option<bool> {
    let (width, second_min, second_max) = match prefix[0] {
        0x00..=0x7F => (1, 0, 0),
        0xC2..=0xDF => (2, 0x80, 0xBF),
        0xE0 => (3, 0xA0, 0xBF),
        0xE1..=0xEC | 0xEE..=0xEF => (3, 0x80, 0xBF),
        0xED => (3, 0x80, 0x9F),
        0xF0 => (4, 0x90, 0xBF),
        0xF1..=0xF3 => (4, 0x80, 0xBF),
        0xF4 => (4, 0x80, 0x8F),
        _ => return None,
    };
    if prefix.len() > width
        || prefix
            .get(1)
            .is_some_and(|b| !(second_min..=second_max).contains(b))
        || prefix.iter().skip(2).any(|b| !(0x80..=0xBF).contains(b))
    {
        return None;
    }
    Some(prefix.len() == width)
}

fn reverse_span(bytes: &[u8], start: usize, end: usize) -> Span {
    for left in start.max(end.saturating_sub(4))..end {
        let suffix = &bytes[left..end];
        match classify_prefix(suffix) {
            Some(true) => {
                return Span {
                    start: left,
                    end,
                    scalar: Some(from_utf8(suffix).unwrap().chars().next().unwrap()),
                };
            }
            Some(false) => {
                return Span {
                    start: left,
                    end,
                    scalar: None,
                }
            }
            None => {}
        }
    }
    Span {
        start: end - 1,
        end,
        scalar: None,
    }
}

fn step<I: DoubleEndedIterator + FusedIterator>(iter: &mut I, front: bool) -> Option<I::Item> {
    if front {
        iter.next()
    } else {
        iter.next_back()
    }
}

fn equal<T: Debug + PartialEq>(actual: T, expected: T, bytes: &[u8], front: bool) {
    assert_eq!(actual, expected, "input={bytes:02X?}, front={front}");
}

fn check_bytes(bytes: &[u8], pattern: u64) {
    let spans = standard_spans(bytes);
    let mut expected = VecDeque::from(spans.clone());
    let collected: String = bytes.chars().collect();
    assert_eq!(collected, String::from_utf8_lossy(bytes), "{bytes:02X?}");

    let mut plain = bytes.chars();
    let mut plain_indices = bytes.char_indices();
    let mut reporting = ErrorReportingUtf8Chars::new(bytes);
    let mut reporting_indices = ErrorReportingUtf8CharIndices::new(bytes);
    let mut tagged = Utf8CharsWithHandler::new(bytes, Tagged);
    let mut tagged_indices = Utf8CharIndicesWithHandler::new(bytes, Tagged);
    let mut left = 0;
    let mut right = bytes.len();
    for turn in 0..spans.len() {
        let front = (pattern.rotate_right((turn % 64) as u32) & 1) != 0;
        let hint = (right.saturating_sub(left).div_ceil(4), Some(right - left));
        assert_eq!(plain.size_hint(), hint, "{bytes:02X?}");
        assert_eq!(tagged_indices.size_hint(), hint, "{bytes:02X?}");
        assert!((hint.0..=hint.1.unwrap()).contains(&expected.len()));
        let span = if front {
            let span = expected.pop_front().unwrap();
            left = span.end;
            span
        } else {
            let span = expected.pop_back().unwrap();
            equal(reverse_span(bytes, left, right), span, bytes, front);
            right = span.start;
            span
        };
        let scalar = span.scalar.unwrap_or(char::REPLACEMENT_CHARACTER);
        let tag = span.scalar.map_or(0, |_| span.end - span.start);
        equal(step(&mut plain, front), Some(scalar), bytes, front);
        equal(
            step(&mut plain_indices, front),
            Some((span.start, scalar)),
            bytes,
            front,
        );
        equal(
            step(&mut reporting, front).map(Result::ok),
            Some(span.scalar),
            bytes,
            front,
        );
        equal(
            step(&mut reporting_indices, front).map(|(i, result)| (i, result.ok())),
            Some((span.start, span.scalar)),
            bytes,
            front,
        );
        equal(step(&mut tagged, front), Some((tag, scalar)), bytes, front);
        equal(
            step(&mut tagged_indices, front),
            Some((span.start, (tag, scalar))),
            bytes,
            front,
        );
        let remainder = &bytes[left..right];
        equal(plain.as_slice(), remainder, bytes, front);
        equal(plain_indices.as_slice(), remainder, bytes, front);
        equal(reporting.as_slice(), remainder, bytes, front);
        equal(reporting_indices.as_slice(), remainder, bytes, front);
        equal(tagged.as_slice(), remainder, bytes, front);
        equal(tagged_indices.as_slice(), remainder, bytes, front);
        equal(tagged_indices.offset(), left, bytes, front);
    }
    for front in [true, false, true, false] {
        equal(step(&mut plain, front), None, bytes, front);
        equal(step(&mut plain_indices, front), None, bytes, front);
        equal(step(&mut reporting, front), None, bytes, front);
        equal(step(&mut reporting_indices, front), None, bytes, front);
        equal(step(&mut tagged, front), None, bytes, front);
        equal(step(&mut tagged_indices, front), None, bytes, front);
    }
}

fn check_str(input: &str) {
    let mut expected = input.char_indices();
    let mut chars = CharsWithHandler::new(input, Tagged);
    let mut indices = CharIndicesWithHandler::new(input, Tagged);
    for turn in 0..input.chars().count() {
        let front = turn % 2 == 0;
        let (index, scalar) = if front {
            expected.next()
        } else {
            expected.next_back()
        }
        .unwrap();
        let item = (scalar.len_utf8(), scalar);
        assert_eq!(step(&mut chars, front), Some(item));
        assert_eq!(step(&mut indices, front), Some((index, item)));
        assert_eq!(chars.as_str(), expected.as_str());
        assert_eq!(indices.as_str(), expected.as_str());
        assert_eq!(indices.offset(), expected.offset());
    }

    for bound in 0xC2..=0xF4 {
        let lead = LeadForMultiByte::try_new(bound).unwrap();
        let mut expected = input.char_indices();
        let mut actual = CharsWithHandler::new(input, Tagged);
        loop {
            let item = expected.find(|(index, _)| input.as_bytes()[*index] >= bound);
            assert_eq!(
                actual.next_with_minimum_lead(lead),
                item.map(|(_, scalar)| (scalar.len_utf8(), scalar)),
            );
            assert_eq!(actual.as_str(), expected.as_str());
            if item.is_none() {
                break;
            }
        }
    }
}

fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn main() {
    let mut inputs = 0;
    let mut check = |bytes: &[u8], mixed_pattern| {
        for pattern in [u64::MAX, 0, mixed_pattern] {
            check_bytes(bytes, pattern);
        }
        inputs += 1;
    };
    check(b"", 0);
    for a in 0..=255 {
        check(&[a], 0x5555);
        for b in 0..=255 {
            check(&[a, b], 0x5555);
        }
    }
    let boundaries = [
        0, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC2, 0xDF, 0xE0, 0xED, 0xEF, 0xF0,
        0xF4, 0xF5, 0xFF,
    ];
    for first in 0..=255 {
        for second in boundaries {
            for third in boundaries {
                check(&[first, second, third], 0x5555);
                for fourth in boundaries {
                    check(&[first, second, third, fourth], 0x5555);
                }
            }
        }
    }
    let mut state = 0x61b1_78a4_2fd7_87a3;
    for _ in 0..20_000 {
        let mut bytes = [0; 64];
        let len = (random(&mut state) % 65) as usize;
        for byte in &mut bytes[..len] {
            *byte = random(&mut state) as u8;
        }
        check(&bytes[..len], random(&mut state));
    }
    for input in [
        "",
        "abc",
        "aé雪𐍈b",
        "\u{80}\u{7ff}\u{800}\u{d7ff}\u{e000}\u{ffff}\u{10000}\u{10ffff}",
    ] {
        check(input.as_bytes(), 0x5555);
        check_str(input);
    }
    println!("{inputs} byte inputs checked in forward, backward and mixed order");
    println!("four valid strings checked with every multibyte minimum lead");
}
