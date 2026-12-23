use std::{borrow::Cow, io};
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
struct Sink(Vec<u8>, usize);
impl io::Write for Sink {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.0.len() == self.1 {
            return Err(io::ErrorKind::BrokenPipe.into());
        }
        let n = bytes.len().min(1);
        self.0.extend_from_slice(&bytes[..n]);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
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
            assert_eq!(format!("{w}"), enc);
            let mut prefix = String::from(">");
            w.append_to(&mut prefix);
            assert_eq!(prefix, format!(">{enc}"));
            for cap in (if failures { 0 } else { enc.len() })..=enc.len() {
                let mut sink = Sink(vec![], cap);
                let r = w.write(&mut sink);
                assert_eq!(
                    r.err().map(|e| e.kind()),
                    (cap < enc.len()).then_some(io::ErrorKind::BrokenPipe)
                );
                assert_eq!(sink.0, &enc.as_bytes()[..cap]);
            }
            if let Ok(s) = std::str::from_utf8(input) {
                assert_eq!($lib::Encoded::str(s).to_string(), enc);
                assert_eq!($lib::encode(s), enc);
                assert_eq!(
                    $lib::decode(s).map(Cow::into_owned),
                    String::from_utf8(dec.clone())
                );
            }
        }};
    }
    verify!(release);
    verify!(adapted);
}
fn main() {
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
