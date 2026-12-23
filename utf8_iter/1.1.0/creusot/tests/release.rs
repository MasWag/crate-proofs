use std::iter::FusedIterator;

use utf8_iter as release;
use utf8_iter_creusot as adapted;
use utf_types::utf8::LeadForMultiByte;

fn step<I: DoubleEndedIterator + FusedIterator>(iter: &mut I, front: bool) -> Option<I::Item> {
    if front {
        iter.next()
    } else {
        iter.next_back()
    }
}

fn check(bytes: &[u8], directions: u64) {
    fn normalize_index<E>((index, value): (usize, Result<char, E>)) -> (usize, Option<char>) {
        (index, value.ok())
    }

    let mut adapted_plain = adapted::Utf8Chars::new(bytes);
    let mut release_plain = release::Utf8Chars::new(bytes);
    let mut adapted_index = adapted::Utf8CharIndices::new(bytes);
    let mut release_index = release::Utf8CharIndices::new(bytes);
    let mut adapted_report = adapted::ErrorReportingUtf8Chars::new(bytes);
    let mut release_report = release::ErrorReportingUtf8Chars::new(bytes);
    let mut adapted_report_index = adapted::ErrorReportingUtf8CharIndices::new(bytes);
    let mut release_report_index = release::ErrorReportingUtf8CharIndices::new(bytes);

    macro_rules! compare {
        ($actual:expr, $expected:expr, $turn:expr) => {
            assert_eq!(
                $actual, $expected,
                "input={bytes:02X?}, directions={directions:#018X}, turn={}",
                $turn
            )
        };
    }

    compare!(
        Iterator::last(adapted::Utf8Chars::new(bytes)),
        Iterator::last(release::Utf8Chars::new(bytes)),
        0
    );
    compare!(
        Iterator::last(adapted::Utf8CharIndices::new(bytes)),
        Iterator::last(release::Utf8CharIndices::new(bytes)),
        0
    );
    compare!(
        Iterator::last(adapted::ErrorReportingUtf8Chars::new(bytes)).map(Result::ok),
        Iterator::last(release::ErrorReportingUtf8Chars::new(bytes)).map(Result::ok),
        0
    );
    compare!(
        Iterator::last(adapted::ErrorReportingUtf8CharIndices::new(bytes)).map(normalize_index),
        Iterator::last(release::ErrorReportingUtf8CharIndices::new(bytes)).map(normalize_index),
        0
    );
    macro_rules! compare_count {
        ($name:ident) => {
            compare!(
                Iterator::count(adapted::$name::new(bytes)),
                Iterator::count(release::$name::new(bytes)),
                0
            )
        };
    }

    compare_count!(Utf8Chars);
    compare_count!(Utf8CharIndices);
    compare_count!(ErrorReportingUtf8Chars);
    compare_count!(ErrorReportingUtf8CharIndices);

    let mut exhausted_steps = 0;
    for turn in 0..bytes.len() + 4 {
        let front = (directions >> (turn % u64::BITS as usize)) & 1 != 0;

        compare!(
            Iterator::size_hint(&adapted_plain),
            release_plain.size_hint(),
            turn
        );
        compare!(
            Iterator::size_hint(&adapted_index),
            release_index.size_hint(),
            turn
        );
        compare!(
            Iterator::size_hint(&adapted_report),
            release_report.size_hint(),
            turn
        );
        compare!(
            Iterator::size_hint(&adapted_report_index),
            release_report_index.size_hint(),
            turn
        );

        let expected = step(&mut release_plain, front);
        compare!(step(&mut adapted_plain, front), expected, turn);
        compare!(
            step(&mut adapted_index, front),
            step(&mut release_index, front),
            turn
        );
        compare!(
            step(&mut adapted_report, front).map(Result::ok),
            step(&mut release_report, front).map(Result::ok),
            turn
        );
        compare!(
            step(&mut adapted_report_index, front).map(normalize_index),
            step(&mut release_report_index, front).map(normalize_index),
            turn
        );
        compare!(adapted_plain.as_slice(), release_plain.as_slice(), turn);
        compare!(adapted_index.as_slice(), release_index.as_slice(), turn);
        compare!(adapted_report.as_slice(), release_report.as_slice(), turn);
        compare!(
            adapted_report_index.as_slice(),
            release_report_index.as_slice(),
            turn
        );
        compare!(adapted_index.offset(), release_index.offset(), turn);
        compare!(
            adapted_report_index.offset(),
            release_report_index.offset(),
            turn
        );

        if expected.is_none() {
            exhausted_steps += 1;
            if exhausted_steps == 4 {
                break;
            }
        }
    }
    assert_eq!(exhausted_steps, 4);
}

fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

#[test]
fn all_unicode_scalars() {
    let mut count = 0;
    for value in 0..=0x10_FFFF {
        if let Some(scalar) = char::from_u32(value) {
            let mut buffer = [0; 4];
            let bytes = scalar.encode_utf8(&mut buffer).as_bytes();
            check(bytes, u64::MAX);
            check(bytes, 0);
            count += 1;
        }
    }
    println!("{count} valid scalars checked in each direction");
}

#[test]
fn byte_boundaries_and_mixed_schedules() {
    let mut count = 0;
    let mut check_input = |bytes: &[u8], pattern: u64| {
        for directions in [u64::MAX, 0, !pattern, pattern] {
            check(bytes, directions);
        }
        count += 1;
    };
    check_input(b"", 0x5555);
    for a in 0..=255 {
        check_input(&[a], 0x5555);
        for b in 0..=255 {
            check_input(&[a, b], 0x5555);
        }
    }
    let boundaries = [
        0x00, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0, 0xC2, 0xDF, 0xE0, 0xED, 0xEF, 0xF0,
        0xF4, 0xF5, 0xFF,
    ];
    for first in 0..=255 {
        for second in boundaries {
            for third in boundaries {
                check_input(&[first, second, third], 0x5555);
                for fourth in boundaries {
                    check_input(&[first, second, third, fourth], 0x5555);
                }
            }
        }
    }
    for bytes in [
        &b"a\xE2\x82b"[..],
        b"\xF0\x90\x80\xEF\xBF\xBD\xC2\xF0\x90",
        b"\xED\xA0\x80abc\xF4\x90\x80\x80",
    ] {
        check_input(bytes, 0x5555);
    }
    let mut state = 0x61B1_78A4_2FD7_87A3;
    for _ in 0..20_000 {
        let mut bytes = [0; 64];
        let len = (random(&mut state) % 65) as usize;
        for byte in &mut bytes[..len] {
            *byte = random(&mut state) as u8;
        }
        check_input(&bytes[..len], random(&mut state));
    }
    println!("{count} byte inputs checked in four schedules");
}

#[test]
fn count_after_mixed_consumption() {
    for bytes in [
        &b""[..],
        b"\xC2",
        b"a\xC2\xA2\xE2\x82b\xFF\xEF\xBF\xBD\xF0\x90\x80",
        b"\xF4\x8F\xBF\xBF\xED\xA0\x80abc",
        "aé雪𐍈b".as_bytes(),
    ] {
        macro_rules! compare_pending_count {
            ($name:ident) => {{
                for pattern in [0b0101, 0b1010] {
                    for steps in 0..=4 {
                        let mut actual = adapted::$name::new(bytes);
                        let mut expected = release::$name::new(bytes);
                        for bit in 0..steps {
                            let front = (pattern >> bit) & 1 != 0;
                            step(&mut actual, front);
                            step(&mut expected, front);
                        }
                        assert_eq!(actual.as_slice(), expected.as_slice(), "{bytes:02X?}");
                        assert_eq!(actual.clone().as_slice(), expected.clone().as_slice());
                        assert_eq!(
                            Iterator::count(actual.clone()),
                            Iterator::count(expected.clone())
                        );
                        assert_eq!(
                            Iterator::count(actual),
                            Iterator::count(expected),
                            "input={bytes:02X?}, pattern={pattern:04b}, steps={steps}"
                        );
                    }
                }
            }};
        }
        compare_pending_count!(Utf8Chars);
        compare_pending_count!(Utf8CharIndices);
        compare_pending_count!(ErrorReportingUtf8Chars);
        compare_pending_count!(ErrorReportingUtf8CharIndices);
        assert_eq!(
            adapted::Utf8CharsEx::chars(bytes).collect::<Vec<_>>(),
            release::Utf8CharsEx::chars(bytes).collect::<Vec<_>>()
        );
        assert_eq!(
            adapted::Utf8CharsEx::char_indices(bytes).collect::<Vec<_>>(),
            release::Utf8CharsEx::char_indices(bytes).collect::<Vec<_>>()
        );
    }
}

#[test]
fn valid_strings_and_minimum_leads() {
    // Include the first and last scalar for each multibyte lead.
    let mut first = [None; 256];
    let mut last = [None; 256];
    for scalar in (0x80..=0x10_FFFF).filter_map(char::from_u32) {
        let lead = scalar.encode_utf8(&mut [0; 4]).as_bytes()[0] as usize;
        first[lead].get_or_insert(scalar);
        last[lead] = Some(scalar);
    }
    let all_leads: String = first
        .into_iter()
        .zip(last)
        .flat_map(|(first, last)| [first, last])
        .flatten()
        .collect();

    let strings = [
        "",
        "plain ASCII\0",
        "aé雪𐍈b",
        "\u{7f}\u{80}\u{7ff}\u{800}\u{d7ff}\u{e000}\u{ffff}\u{10000}\u{10ffff}",
        all_leads.as_str(),
    ];

    for text in strings {
        let count = text.chars().count();
        for directions in [u64::MAX, 0, 0x5555_5555_5555_5555, 0xAAAA_AAAA_AAAA_AAAA] {
            let mut actual = adapted::StrChars::new(text);
            let mut expected = release::CharsWithHandler::new(text, release::DefaultHandler::new());
            let mut actual_indices = adapted::StrCharIndices::new(text);
            let mut expected_indices =
                release::CharIndicesWithHandler::new(text, release::DefaultHandler::new());
            for turn in 0..count + 4 {
                assert_eq!(actual.size_hint(), expected.size_hint());
                assert_eq!(actual_indices.size_hint(), expected_indices.size_hint());
                assert_eq!(actual.as_str(), expected.as_str());
                assert_eq!(actual_indices.as_str(), expected_indices.as_str());
                assert_eq!(actual_indices.offset(), expected_indices.offset());
                assert_eq!(actual.clone().count(), expected.clone().count());
                assert_eq!(actual.clone().last(), expected.clone().last());
                assert_eq!(
                    actual_indices.clone().count(),
                    expected_indices.clone().count()
                );
                assert_eq!(
                    actual_indices.clone().last(),
                    expected_indices.clone().last()
                );

                let front = directions >> (turn % u64::BITS as usize) & 1 != 0;
                let scalar = if front {
                    actual.next()
                } else {
                    actual.next_back()
                };
                let indexed = if front {
                    actual_indices.next()
                } else {
                    actual_indices.next_back()
                };
                assert_eq!(
                    scalar,
                    step(&mut expected, front),
                    "text={text:?}, turn={turn}"
                );
                assert_eq!(
                    indexed,
                    step(&mut expected_indices, front),
                    "text={text:?}, turn={turn}"
                );
            }
            assert_eq!(actual.count(), expected.count());
            assert_eq!(actual_indices.count(), expected_indices.count());
        }

        for bound in 0xC2..=0xF4 {
            for consume_edges in [false, true] {
                let mut actual = adapted::StrChars::new(text);
                let mut expected =
                    release::CharsWithHandler::new(text, release::DefaultHandler::new());
                if consume_edges {
                    assert_eq!(actual.next(), expected.next());
                    assert_eq!(actual.next_back(), expected.next_back());
                }
                let lead = LeadForMultiByte::try_new(bound).unwrap();
                loop {
                    let value = actual.next_with_minimum_lead(bound);
                    assert_eq!(
                        value,
                        expected.next_with_minimum_lead(lead),
                        "text={text:?}, bound={bound:#04X}"
                    );
                    assert_eq!(
                        actual.as_str(),
                        expected.as_str(),
                        "text={text:?}, bound={bound:#04X}"
                    );
                    if value.is_none() {
                        break;
                    }
                }
            }
        }
    }
    println!(
        "{} valid strings checked in four schedules and across all 51 multibyte lead bounds",
        strings.len()
    );
}
