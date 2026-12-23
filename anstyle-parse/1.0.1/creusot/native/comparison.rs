//! Native comparison of the annotated Creusot copy (`annotated`, with the embedded utf8parse
//! module) against the release crate (`release`, linked to the registry utf8parse 0.2.2).
//! Finite observations only; this is not a proof of equivalence.

use annotated::CharAccumulator as _;
use release::CharAccumulator as _;

#[derive(Default)]
struct Log(Vec<String>);

macro_rules! recorder {
    ($krate:ident) => {
        impl $krate::Perform for Log {
            fn print(&mut self, c: char) { self.0.push(format!("print {c:?}")); }
            fn execute(&mut self, b: u8) { self.0.push(format!("execute {b}")); }
            fn hook(&mut self, p: &$krate::Params, i: &[u8], ig: bool, a: u8) {
                let p: Vec<Vec<u16>> = p.iter().map(|g| g.to_vec()).collect();
                self.0.push(format!("hook {p:?} {i:?} {ig} {a}"));
            }
            fn put(&mut self, b: u8) { self.0.push(format!("put {b}")); }
            fn unhook(&mut self) { self.0.push("unhook".into()); }
            fn osc_dispatch(&mut self, p: &[&[u8]], bt: bool) {
                self.0.push(format!("osc {p:?} {bt}"));
            }
            fn csi_dispatch(&mut self, p: &$krate::Params, i: &[u8], ig: bool, a: u8) {
                let p: Vec<Vec<u16>> = p.iter().map(|g| g.to_vec()).collect();
                self.0.push(format!("csi {p:?} {i:?} {ig} {a}"));
            }
            fn esc_dispatch(&mut self, i: &[u8], ig: bool, b: u8) {
                self.0.push(format!("esc {i:?} {ig} {b}"));
            }
        }
    };
}

recorder!(release);
struct ALog(Log);
impl annotated::Perform for ALog {
    fn print(&mut self, c: char) { release::Perform::print(&mut self.0, c) }
    fn execute(&mut self, b: u8) { release::Perform::execute(&mut self.0, b) }
    fn hook(&mut self, p: &annotated::Params, i: &[u8], ig: bool, a: u8) {
        let p: Vec<Vec<u16>> = p.iter().map(|g| g.to_vec()).collect();
        self.0 .0.push(format!("hook {p:?} {i:?} {ig} {a}"));
    }
    fn put(&mut self, b: u8) { release::Perform::put(&mut self.0, b) }
    fn unhook(&mut self) { release::Perform::unhook(&mut self.0) }
    fn osc_dispatch(&mut self, p: &[&[u8]], bt: bool) { release::Perform::osc_dispatch(&mut self.0, p, bt) }
    fn csi_dispatch(&mut self, p: &annotated::Params, i: &[u8], ig: bool, a: u8) {
        let p: Vec<Vec<u16>> = p.iter().map(|g| g.to_vec()).collect();
        self.0 .0.push(format!("csi {p:?} {i:?} {ig} {a}"));
    }
    fn esc_dispatch(&mut self, i: &[u8], ig: bool, b: u8) { release::Perform::esc_dispatch(&mut self.0, i, ig, b) }
}

/// Feed `bytes` to fresh `Utf8Parser`s of both crates and compare every step: the returned
/// value, the Debug rendering of the state, clone and equality observations.
fn compare_add(bytes: &[u8]) {
    let mut r = release::Utf8Parser::default();
    let mut a = annotated::Utf8Parser::default();
    for (i, &b) in bytes.iter().enumerate() {
        let before_r = r.clone();
        let before_a = a.clone();
        let x = r.add(b);
        let y = a.add(b);
        assert_eq!(x, y, "add output at {i} for {bytes:02x?}");
        assert_eq!(format!("{r:?}"), format!("{a:?}"), "state at {i} for {bytes:02x?}");
        assert_eq!(r == before_r, a == before_a, "eq at {i} for {bytes:02x?}");
        assert_eq!(format!("{:?}", a.clone()), format!("{a:?}"));
        assert!(a == a.clone());
    }
}

/// Feed `bytes` to fresh parsers of both crates and compare the performer events and the
/// Debug rendering of the parser state after every byte.
fn compare_parser(bytes: &[u8]) {
    let mut r = release::Parser::<release::Utf8Parser>::new();
    let mut a = annotated::Parser::<annotated::Utf8Parser>::new();
    let mut lr = Log::default();
    let mut la = ALog(Log::default());
    for (i, &b) in bytes.iter().enumerate() {
        r.advance(&mut lr, b);
        a.advance(&mut la, b);
        assert_eq!(lr.0, la.0 .0, "events at {i} for {bytes:02x?}");
        assert_eq!(format!("{r:?}"), format!("{a:?}"), "parser at {i} for {bytes:02x?}");
    }
}

fn main() {
    // Construction.
    assert_eq!(format!("{:?}", release::Parser::<release::Utf8Parser>::new()),
               format!("{:?}", annotated::Parser::<annotated::Utf8Parser>::new()));
    assert_eq!(format!("{:?}", release::Parser::<release::Utf8Parser>::default()),
               format!("{:?}", annotated::Parser::<annotated::Utf8Parser>::default()));
    assert_eq!(format!("{:?}", annotated::Parser::<annotated::Utf8Parser>::new()),
               format!("{:?}", annotated::Parser::<annotated::Utf8Parser>::default()));
    assert_eq!(format!("{:?}", release::Utf8Parser::default()),
               format!("{:?}", annotated::Utf8Parser::default()));
    let mut count = 0u64;
    // All 1- and 2-byte sequences.
    for x in 0..=255u8 {
        let expected = if x < 16 { Ok(x) } else { Err(x) };
        assert_eq!(release::state::State::try_from(x).map(|v| v as u8), expected);
        assert_eq!(annotated::state::State::try_from(x).map(|v| v as u8), expected);
        assert_eq!(release::state::Action::try_from(x).map(|v| v as u8), expected);
        assert_eq!(annotated::state::Action::try_from(x).map(|v| v as u8), expected);
        count += 2;
        compare_add(&[x]);
        compare_parser(&[x]);
        count += 2;
        for y in 0..=255u8 {
            compare_add(&[x, y]);
            compare_parser(&[x, y]);
            count += 2;
        }
    }
    // All 3-byte sequences that start with a lead byte (0xC2..=0xF4).
    for x in 0xC2..=0xF4u8 {
        for y in 0..=255u8 {
            for z in 0..=255u8 {
                compare_add(&[x, y, z]);
                count += 1;
            }
        }
    }
    // Longer inputs: valid UTF-8, truncated and interrupted sequences, escapes.
    let extra: [&[u8]; 12] = [
        "héllo wörld — ✓ 😀 𐍈 \u{10FFFF}".as_bytes(),
        b"\xf0\x9f\x98\x80\xf0\x9f\x98",
        b"\xe0\x80\x80\xed\xa0\x80\xf4\x90\x80\x80\xc0\xaf",
        b"\xc2\xc3\xa9\xe2\x82\xac\xe2\x28\xa1",
        b"\xf0\x90\x80\x41\xf4\x8f\xbf\xbf",
        b"\x1b[1;31mred\x1b[0m\x1b]0;title\x07\x1b]8;;http://x\x1b\\",
        b"\x1bP1;2|data\x1b\\\x1b[?25h\x1b[38:5:1m",
        b"\x1b[1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31;32;33;34m",
        b"\x1b]1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19\x07",
        b"\x1b[65536;99999999mX\x1b(B\x1b#8",
        b"\xe2\x82\x1b[m\xe2\x82\xac",
        b"plain ascii \x00\x07\x08\x7f\x9c\x90x\x9c",
    ];
    for bytes in extra {
        compare_add(bytes);
        compare_parser(bytes);
        count += 2;
    }
    println!("native comparison passed: {count} input comparisons");
}
