use clap_lex::{OsStrExt as Lex, RawArgs};
use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
fn check(x: &[u8]) {
    let h = OsStr::from_bytes(x);
    assert_eq!(h.try_str(), std::str::from_utf8(x));
    for n in ["", "a", "aa", "=", "-", "é", "😀", "\0"] {
        let m = n.as_bytes();
        let k = if m.is_empty() {
            Some(0)
        } else {
            x.windows(m.len()).position(|w| w == m)
        };
        assert_eq!(Lex::find(h, n), k);
        assert_eq!(Lex::contains(h, n), k.is_some());
        assert_eq!(Lex::starts_with(h, n), x.starts_with(m));
        assert_eq!(
            Lex::strip_prefix(h, n).map(OsStr::as_bytes),
            x.strip_prefix(m)
        );
        assert_eq!(
            Lex::split_once(h, n).map(|(a, b)| (a.as_bytes(), b.as_bytes())),
            k.map(|i| (&x[..i], &x[i + m.len()..]))
        );
        if !m.is_empty() {
            let v = Lex::split(h, n).map(OsStr::as_bytes).collect::<Vec<_>>();
            assert!(v.iter().all(|part| !part.windows(m.len()).any(|w| w == m)));
            assert_eq!(v.join(m), x);
        }
    }
    if x.is_empty() || x[0] == 45 {
        return;
    }
    let val = [b"-".as_slice(), x].concat();
    let args = RawArgs::new([OsStr::from_bytes(&val)]);
    let fs = args.next(&mut args.cursor()).unwrap().to_short().unwrap();
    let valid = std::str::from_utf8(x)
        .map(|s| s.len())
        .unwrap_or_else(|e| e.valid_up_to());
    let prefix = std::str::from_utf8(&x[..valid]).unwrap();
    let mut f = fs.clone();
    for (i, c) in prefix.char_indices() {
        assert_eq!(f.clone().next_value_os().unwrap().as_bytes(), &x[i..]);
        assert_eq!(f.next(), Some(Ok(c)));
    }
    if valid < x.len() {
        assert_eq!(f.next_flag(), Some(Err(OsStr::from_bytes(&x[valid..]))));
    }
    assert!(f.is_empty() && f.next().is_none());
    for n in 0..=x.len() + 1 {
        let mut g = fs.clone();
        let count = prefix.chars().count();
        assert_eq!(
            g.advance_by(n),
            if n <= count { Ok(()) } else { Err(count) }
        );
        let i = if n > count {
            x.len()
        } else {
            prefix.chars().take(n).map(char::len_utf8).sum()
        };
        assert_eq!(
            g.next_value_os().map(OsStr::as_bytes),
            (i < x.len()).then_some(&x[i..])
        );
        assert!(g.is_empty());
    }
}
fn main() {
    for n in 0..=65535u16 {
        check(&n.to_le_bytes());
    }
    for x in ["", "a", "aaa", "éa", "😀😀", "aa=aa", "aé😀", "\0x"] {
        check(x.as_bytes());
    }
    check(b"a\xc3\xa9\xffz");
    println!("Passed 65545 cases");
}
