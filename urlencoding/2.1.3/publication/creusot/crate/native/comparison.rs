use std::{borrow::Cow, io};
use urlencoding as release;
use urlencoding_creusot as adapted;
fn reference(input: &[u8]) -> (String, Vec<u8>) {
    let mut text = String::new();
    for &b in input {
        if b.is_ascii_alphanumeric() || b"-._~".contains(&b) {
            text.push(b as char)
        } else {
            text.push_str(&format!("%{b:02X}"));
        }
    }
    let mut bytes = Vec::new();
    let mut rest = input;
    while let Some((&head, tail)) = rest.split_first() {
        rest = tail;
        if let (b'%', [a, b, more @ ..]) = (head, tail) {
            if let (Some(hi), Some(lo)) = ((*a as char).to_digit(16), (*b as char).to_digit(16)) {
                bytes.push((hi * 16 + lo) as u8);
                rest = more;
                continue;
            }
        }
        bytes.push(head);
    }
    (text, bytes)
}
fn check(input: &[u8], failures: bool) {
    let (enc, dec) = reference(input);
    macro_rules! verify {
        ($lib:ident) => {{
            let actual = $lib::encode_binary(input);
            assert_eq!(actual, enc);
            assert_eq!(matches!(actual, Cow::Borrowed(_)), enc.as_bytes() == input);
            let decoded = $lib::decode_binary(input);
            assert_eq!(decoded.as_ref(), dec);
            assert_eq!(matches!(decoded, Cow::Borrowed(_)), !input.contains(&b'%'));
            assert_eq!($lib::decode_binary(enc.as_bytes()).as_ref(), input);
            let w = $lib::Encoded::new(input);
            assert_eq!(w.to_str(), enc);
            assert_eq!(w.to_string(), enc);

            let mut prefix = String::from(">");
            w.append_to(&mut prefix);
            assert_eq!(prefix, format!(">{enc}"));
            if let Ok(s) = std::str::from_utf8(input) {
                assert_eq!($lib::Encoded::str(s).to_string(), enc);
                let encoded = $lib::encode(s);
                assert_eq!(encoded, enc);
                assert_eq!(matches!(encoded, Cow::Borrowed(_)), enc.as_bytes() == input);
                if let Ok(cow) = $lib::decode(s) {
                    assert_eq!(matches!(cow, Cow::Borrowed(_)), !input.contains(&b'%'));
                }
                assert_eq!(
                    $lib::decode(s).map(Cow::into_owned),
                    String::from_utf8(dec.clone())
                );
            }
        }};
    }
    verify!(release);
    verify!(adapted);
    if failures {
        compare_writer(input);
    }
}
#[test]
fn release_comparison() {
    let mut n = 0;
    let mut run = |s: &[u8], f| {
        check(s, f);
        n += 1;
    };
    run(&[], true);
    for a in 0..=255 {
        run(&[a], true);
        for b in 0..=255 {
            run(&[a, b], false);
            run(&[b'%', a, b], false);
        }
    }
    for s in [
        "a%2%26b",
        "%",
        "%%0a",
        "test%z%FF",
        "%0%41",
        "a+b%20",
        "%F0%9F%91%BE",
        "%c0%80",
        "👾\0+%25%2b",
        "012.-_~x",
        "%25%s%1G",
    ] {
        run(s.as_bytes(), true)
    }
    for len in 0..=5 {
        for mut v in 0..7usize.pow(len) {
            let s: Vec<_> = (0..len)
                .map(|_| {
                    let c = b"%0Faz+\xff"[v % 7];
                    v /= 7;
                    c
                })
                .collect();
            run(&s, false)
        }
    }
    run(&vec![b'%'; 4096], false);
    run(&vec![b'A'; 4096], false);
    println!("{n} inputs passed for both implementations");
}

// Store the full request before deliberately accepting only part of it.
#[derive(Default, Debug, PartialEq)]
struct Record {
    calls: Vec<Vec<u8>>,
    written: Vec<u8>,
    fail_at: Option<usize>,
    short: bool,
}
impl io::Write for Record {
    fn write(&mut self, chunk: &[u8]) -> io::Result<usize> {
        let i = self.calls.len();
        self.calls.push(chunk.to_vec());
        if self.fail_at == Some(i) {
            return Err(io::ErrorKind::BrokenPipe.into());
        }
        let n = if self.short {
            chunk.len().min(1)
        } else {
            chunk.len()
        };
        self.written.extend_from_slice(&chunk[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
fn compare_writer(input: &[u8]) {
    let expected = reference(input).0;
    let a = release::Encoded::new(input);
    let b = adapted::Encoded::new(input);
    assert_eq!(format!("{a}"), expected);
    assert_eq!(format!("{b}"), expected);
    for short in [false, true] {
        for fail_at in std::iter::once(None).chain((0..expected.len()).map(Some)) {
            let mut s = Record {
                short,
                fail_at,
                ..Record::default()
            };
            let mut t = Record {
                short,
                fail_at,
                ..Record::default()
            };
            let x = a.write(&mut s).err().map(|e| e.kind());
            let y = b.write(&mut t).err().map(|e| e.kind());
            assert_eq!(x, y);
            assert_eq!(s, t);
            if x.is_none() {
                assert_eq!(s.written, expected.as_bytes());
            }
            if fail_at.is_some() && x.is_none() {
                break;
            }
        }
    }
}

impl std::fmt::Write for Record {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        let i = self.calls.len();
        self.calls.push(s.as_bytes().to_vec());
        if self.fail_at == Some(i) {
            return Err(std::fmt::Error);
        }
        self.written.extend_from_slice(s.as_bytes());
        Ok(())
    }
}

#[test]
fn formatter_callbacks() {
    use std::fmt::Write;
    for bytes in [
        b"".as_slice(),
        b"A",
        b"ab +c",
        b"\xff\0%",
        b"hello?\xF0\x9F\x91\xBE",
    ] {
        for at in 0..=bytes.len() {
            let mut a = Record {
                fail_at: Some(at),
                ..Default::default()
            };
            let mut b = Record {
                fail_at: Some(at),
                ..Default::default()
            };
            let expected = write!(&mut a, "{}", release::Encoded::new(bytes));
            let observed = write!(&mut b, "{}", adapted::Encoded::new(bytes));
            assert_eq!(observed, expected);
            assert_eq!(a, b);
        }
    }
}
