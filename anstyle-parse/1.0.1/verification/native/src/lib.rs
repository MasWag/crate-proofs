//! Native reproducers for the anstyle-parse 1.0.1 findings. Each test asserts the
//! observed behavior, so a passing test means the counterexample reproduced.
//! These are native observations, not formal proofs.
#![cfg(test)]

use anstyle_parse::{AsciiParser, CharAccumulator, DefaultCharAccumulator, Params, Parser, Perform};
#[cfg(feature = "utf8")]
use anstyle_parse::Utf8Parser;
use std::panic::{catch_unwind, AssertUnwindSafe};

#[derive(Debug, Clone, PartialEq, Eq)]
enum Event {
    Print(char),
    Execute(u8),
    Csi { groups: Vec<Vec<u16>>, len: usize, hint: (usize, Option<usize>), ignore: bool, action: u8 },
    Other,
}

#[derive(Default)]
struct Recorder {
    events: Vec<Event>,
    last_params: Option<Params>,
}

impl Perform for Recorder {
    fn print(&mut self, c: char) {
        self.events.push(Event::Print(c));
    }
    fn execute(&mut self, byte: u8) {
        self.events.push(Event::Execute(byte));
    }
    fn hook(&mut self, _: &Params, _: &[u8], _: bool, _: u8) {
        self.events.push(Event::Other);
    }
    fn put(&mut self, _: u8) {
        self.events.push(Event::Other);
    }
    fn unhook(&mut self) {
        self.events.push(Event::Other);
    }
    fn osc_dispatch(&mut self, _: &[&[u8]], _: bool) {
        self.events.push(Event::Other);
    }
    fn csi_dispatch(&mut self, params: &Params, _: &[u8], ignore: bool, action: u8) {
        self.events.push(Event::Csi {
            groups: params.iter().map(|g| g.to_vec()).collect(),
            len: params.len(),
            hint: params.iter().size_hint(),
            ignore,
            action,
        });
        self.last_params = Some(params.clone());
    }
    fn esc_dispatch(&mut self, _: &[u8], _: bool, _: u8) {
        self.events.push(Event::Other);
    }
}

fn run<C: CharAccumulator>(parser: &mut Parser<C>, bytes: &[u8]) -> Recorder {
    let mut recorder = Recorder::default();
    for &b in bytes {
        parser.advance(&mut recorder, b);
    }
    recorder
}

/// ANSTYLE-PARSE-001: `ParamsIter::size_hint` counts subparameters, but `next`
/// yields one slice per parameter group.
#[cfg(feature = "utf8")]
#[test]
fn size_hint_lower_bound_exceeds_yielded_items() {
    let mut parser = Parser::<Utf8Parser>::default();
    let recorder = run(&mut parser, b"\x1b[1:2;3m");
    assert_eq!(
        recorder.events,
        vec![Event::Csi {
            groups: vec![vec![1, 2], vec![3]],
            len: 3,
            hint: (3, Some(3)),
            ignore: false,
            action: b'm'
        }]
    );
    let params = recorder.last_params.unwrap();
    let mut iter = params.iter();
    assert_eq!(iter.size_hint(), (3, Some(3)));
    assert_eq!(iter.next(), Some(&[1u16, 2][..]));
    assert_eq!(iter.size_hint(), (1, Some(1)));
    assert_eq!(iter.next(), Some(&[3u16][..]));
    assert_eq!(iter.size_hint(), (0, Some(0)));
    assert_eq!(iter.next(), None);
    assert_eq!(params.iter().count(), 2);
    // `ExactSizeIterator`-style consumers trust the lower bound.
    let collected: Vec<&[u16]> = params.iter().collect();
    assert_eq!(collected.len(), 2);
}

/// ANSTYLE-PARSE-002: `Params` equality compares storage beyond `len()`.
#[cfg(feature = "utf8")]
#[test]
fn params_equality_observes_stale_storage() {
    let mut reused = Parser::<Utf8Parser>::default();
    let first = run(&mut reused, b"\x1b[1;2m\x1b[1m");
    let reused_params = first.last_params.unwrap();

    let mut fresh = Parser::<Utf8Parser>::default();
    let second = run(&mut fresh, b"\x1b[1m");
    let fresh_params = second.last_params.unwrap();

    let view = |p: &Params| p.iter().map(|g| g.to_vec()).collect::<Vec<_>>();
    assert_eq!(view(&reused_params), vec![vec![1]]);
    assert_eq!(view(&fresh_params), vec![vec![1]]);
    assert_eq!(reused_params.len(), fresh_params.len());
    assert_eq!(format!("{reused_params:?}"), format!("{fresh_params:?}"));
    assert_ne!(reused_params, fresh_params);

    // The derived `Parser` equality has the same property: a parser that has
    // finished a CSI sequence differs from a new parser, although both are in
    // the ground state and react identically to later input.
    let mut used = Parser::<Utf8Parser>::default();
    let _ = run(&mut used, b"\x1b[1;2m");
    let mut new = Parser::<Utf8Parser>::default();
    assert_ne!(used, new);
    let probe = b"a\x1b[5;6:7mb\x1b]0;t\x07\xc3\xa9";
    assert_eq!(run(&mut used, probe).events, run(&mut new, probe).events);

    // Two parsers that have both just entered the escape state hold the same
    // logical state (no parameters, no intermediates), yet compare unequal
    // because one still stores the parameter 5 from an earlier sequence.
    let mut after_csi = Parser::<Utf8Parser>::default();
    let _ = run(&mut after_csi, b"\x1b[5m\x1b");
    let mut fresh_escape = Parser::<Utf8Parser>::default();
    let _ = run(&mut fresh_escape, b"\x1b");
    assert_ne!(after_csi, fresh_escape);
    let probe = b"[1;2:3m(B\x1b[?25h";
    assert_eq!(run(&mut after_csi, probe).events, run(&mut fresh_escape, probe).events);
}

/// ANSTYLE-PARSE-003: `Parser<AsciiParser>` panics on a UTF-8 lead byte.
#[test]
fn ascii_parser_panics_on_utf8_lead_byte() {
    for byte in [0xc2u8, 0xc3, 0xe2, 0xf0, 0xf4] {
        let mut parser = Parser::<AsciiParser>::default();
        let mut recorder = Recorder::default();
        let result = catch_unwind(AssertUnwindSafe(|| parser.advance(&mut recorder, byte)));
        let payload = result.expect_err("advance should panic");
        let message = payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_default();
        assert!(message.contains("multi-byte UTF8 characters are unsupported"), "{message}");
    }
    // Other non-ASCII bytes are ignored or executed without panicking.
    for byte in (0x80u8..=0xc1).chain(0xf5..=0xff) {
        let mut parser = Parser::<AsciiParser>::default();
        let mut recorder = Recorder::default();
        parser.advance(&mut recorder, byte);
    }
}

/// ANSTYLE-PARSE-004: the byte that ends an invalid UTF-8 sequence is consumed.
#[cfg(feature = "utf8")]
#[test]
fn invalid_utf8_sequence_consumes_following_byte() {
    // A three-byte lead followed by ESC [ 3 1 m.
    let mut parser = Parser::<Utf8Parser>::default();
    let recorder = run(&mut parser, b"\xe2\x1b[31m");
    assert_eq!(
        recorder.events,
        vec![
            Event::Print('\u{fffd}'),
            Event::Print('['),
            Event::Print('3'),
            Event::Print('1'),
            Event::Print('m'),
        ]
    );
    // The same escape sequence is recognized without the stray lead byte.
    let mut parser = Parser::<Utf8Parser>::default();
    let clean = run(&mut parser, b"\x1b[31m");
    assert!(matches!(clean.events.as_slice(), [Event::Csi { action: b'm', .. }]));

    // Printable ASCII after a truncated sequence disappears.
    let mut parser = Parser::<Utf8Parser>::default();
    let recorder = run(&mut parser, b"\xc3A");
    assert_eq!(recorder.events, vec![Event::Print('\u{fffd}')]);
    assert_eq!(String::from_utf8_lossy(b"\xc3A"), "\u{fffd}A");

    // A lead byte that interrupts a sequence is consumed too: for `C2 C3 A9` the
    // parser prints one U+FFFD; `C3` is swallowed and the orphaned continuation
    // byte `A9` is then ignored in the ground state, so 'é' is lost
    // (from_utf8_lossy gives U+FFFD followed by 'é').
    let mut parser = Parser::<Utf8Parser>::default();
    let recorder = run(&mut parser, b"\xc2\xc3\xa9");
    assert_eq!(recorder.events, vec![Event::Print('\u{fffd}')]);
    assert_eq!(String::from_utf8_lossy(b"\xc2\xc3\xa9"), "\u{fffd}\u{e9}");

    // A control character after a truncated sequence is not executed.
    let mut parser = Parser::<Utf8Parser>::default();
    let recorder = run(&mut parser, b"\xc3\n");
    assert_eq!(recorder.events, vec![Event::Print('\u{fffd}')]);
}

/// ANSTYLE-PARSE-006: `Parser::new` ignores the parser's type parameter.
#[cfg(feature = "utf8")]
#[test]
fn new_returns_default_accumulator_parser() {
    // `Parser::<AsciiParser>::new()` has type `Parser<Utf8Parser>` with default features.
    let parser: Parser<Utf8Parser> = Parser::<AsciiParser>::new();
    assert_eq!(parser, Parser::<Utf8Parser>::default());
}

/// ANSTYLE-PARSE-003 without the `utf8` feature: the default parser is
/// `Parser<AsciiParser>`, so `Parser::new()` itself panics on a lead byte.
#[cfg(not(feature = "utf8"))]
#[test]
fn default_parser_without_utf8_panics_on_lead_byte() {
    let mut parser: Parser<AsciiParser> = Parser::<DefaultCharAccumulator>::new();
    let mut recorder = Recorder::default();
    let result = catch_unwind(AssertUnwindSafe(|| parser.advance(&mut recorder, 0xc3)));
    assert!(result.is_err());
}

#[cfg(feature = "utf8")]
#[test]
fn default_accumulator_is_utf8() {
    let _: Parser<Utf8Parser> = Parser::<DefaultCharAccumulator>::new();
}

/// A `CharAccumulator` that decodes ISO-8859-1: every byte is one character.
#[derive(Default, Clone, Debug, PartialEq, Eq)]
struct Latin1;

impl CharAccumulator for Latin1 {
    fn add(&mut self, byte: u8) -> Option<char> {
        Some(byte as char)
    }
}

/// ANSTYLE-PARSE-005: a character completed by the first byte leaves the parser
/// in the UTF-8 state, so the next byte bypasses the escape-sequence machine.
#[test]
fn accumulator_completing_on_first_byte_stays_in_utf8_state() {
    let mut parser = Parser::<Latin1>::default();
    let recorder = run(&mut parser, b"\xc9\x1b[m");
    assert_eq!(
        recorder.events,
        vec![
            Event::Print('\u{c9}'),
            Event::Print('\u{1b}'),
            Event::Print('['),
            Event::Print('m'),
        ]
    );
    // After one more byte the parser is back in the ground state.
    let mut parser = Parser::<Latin1>::default();
    let recorder = run(&mut parser, b"\xc9A\x1b[m");
    assert!(matches!(
        recorder.events.as_slice(),
        [Event::Print('\u{c9}'), Event::Print('A'), Event::Csi { action: b'm', .. }]
    ));
}
