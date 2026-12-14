use std::{ffi::OsStr, io::SeekFrom, os::unix::ffi::OsStrExt};

fn check(x: &[u8]) {
    let h = OsStr::from_bytes(x);
    assert_eq!(release::OsStrExt::try_str(h), adapted::OsStrExt::try_str(h));
    for n in ["", "-", "=", "aa", "aba", "\0", "é", "😀"] {
        macro_rules! compare {
            ($f:ident) => {
                assert_eq!(
                    release::OsStrExt::$f(h, n),
                    adapted::OsStrExt::$f(h, n),
                    "{} {x:?} {n:?}",
                    stringify!($f)
                );
            };
        }
        compare!(find);
        compare!(contains);
        compare!(starts_with);
        compare!(strip_prefix);
        compare!(split_once);
        if !n.is_empty() {
            let mut a = release::OsStrExt::split(h, n);
            let mut b = adapted::OsStrExt::split(h, n);
            for _ in 0..x.len() + 3 {
                assert_eq!(a.next(), b.next(), "split {x:?} {n:?}");
            }
        }
    }
    let bytes = [b"-".as_slice(), x].concat();
    let short = OsStr::from_bytes(&bytes);
    let mut a = release::RawArgs::new([short, h]);
    let mut b = adapted::RawArgs::new([short, h]);
    let mut i = a.cursor();
    let mut j = b.cursor();
    for _ in 0..2 {
        assert_eq!(a.peek_os(&i), b.peek_os(&j));
        assert_eq!(
            a.peek(&i).unwrap().to_value_os(),
            b.peek(&j).unwrap().to_value_os()
        );
        let p = a.next(&mut i).unwrap();
        let q = b.next(&mut j).unwrap();
        assert_eq!(p.to_value(), q.to_value());
        assert_eq!(p.is_empty(), q.is_empty());
        assert_eq!(p.is_stdio(), q.is_stdio());
        assert_eq!(p.is_escape(), q.is_escape());
        assert_eq!(p.is_short(), q.is_short());
        assert_eq!(p.is_long(), q.is_long());
        assert_eq!(p.to_long(), q.to_long());
        assert_eq!(p.is_negative_number(), q.is_negative_number());
        assert_eq!(p.to_short().is_some(), q.to_short().is_some());
        for n in 0..=x.len() + 1 {
            if let (Some(mut u), Some(mut v)) = (p.to_short(), q.to_short()) {
                assert_eq!(u.advance_by(n), v.advance_by(n));
                assert_eq!(u.is_empty(), v.is_empty());
                assert_eq!(u.is_negative_number(), v.is_negative_number());
                assert_eq!(u.clone().next_value_os(), v.clone().next_value_os());
                assert_eq!(u.next_flag(), v.next_flag());
                assert_eq!(u.next_value_os(), v.next_value_os());
                assert!(u.next().is_none() && v.next().is_none());
            }
        }
    }
    assert!(a.is_end(&i) && b.is_end(&j));
    assert!(a.next_os(&mut i).is_none() && b.next_os(&mut j).is_none());
    a.seek(&mut i, SeekFrom::Current(-2));
    b.seek(&mut j, SeekFrom::Current(-2));
    assert_eq!(a.peek_os(&i), b.peek_os(&j));
    a.insert(&i, ["injected"]);
    b.insert(&j, ["injected"]);
    assert!(a.remaining(&mut i).eq(b.remaining(&mut j)));
    assert!(a.is_end(&i) && b.is_end(&j));
}
fn main() {
    for n in 0..=u16::MAX {
        check(&n.to_be_bytes());
    }
    let extra: &[&[u8]] = &[
        b"",
        b"-",
        b"aaa",
        b"ababa",
        b"--a=b=c",
        b"--=v",
        "é😀x".as_bytes(),
        b"\xc3\xa9\xffz",
        b"\xf0\x9f\x98",
        b"\0z\0",
        b"1.e3",
    ];
    for x in extra {
        check(x);
    }
    println!("Matched {} release inputs", 65536 + extra.len());
}
