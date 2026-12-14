use std::ffi::OsString;
use std::os::unix::ffi::OsStringExt;

fn compare(bytes: &[u8]) {
    let raw = OsString::from_vec(bytes.to_vec());
    let old = release::RawArgs::new([raw.clone()]);
    let new = adapted::RawArgs::new([raw]);
    let a = old.peek(&old.cursor()).unwrap();
    let b = new.peek(&new.cursor()).unwrap();

    assert_eq!(a.is_empty(), b.is_empty(), "is_empty {bytes:?}");
    assert_eq!(a.is_stdio(), b.is_stdio(), "is_stdio {bytes:?}");
    assert_eq!(a.is_escape(), b.is_escape(), "is_escape {bytes:?}");
    assert_eq!(a.is_short(), b.is_short(), "is_short {bytes:?}");
    assert_eq!(a.is_long(), b.is_long(), "is_long {bytes:?}");
    assert_eq!(
        a.is_negative_number(),
        b.is_negative_number(),
        "number {bytes:?}"
    );
    assert_eq!(a.to_long(), b.to_long(), "to_long {bytes:?}");

    let old_shorts = a.to_short();
    let new_shorts = b.to_short();
    assert_eq!(
        old_shorts.is_some(),
        new_shorts.is_some(),
        "to_short {bytes:?}"
    );
    if let (Some(mut old_shorts), Some(mut new_shorts)) = (old_shorts, new_shorts) {
        loop {
            assert_eq!(
                old_shorts.is_empty(),
                new_shorts.is_empty(),
                "empty shorts {bytes:?}"
            );
            assert_eq!(
                old_shorts.is_negative_number(),
                new_shorts.is_negative_number(),
                "numeric shorts {bytes:?}",
            );
            assert_eq!(
                old_shorts.clone().next_value_os(),
                new_shorts.clone().next_value_os(),
                "short value {bytes:?}",
            );
            let old_flag = old_shorts.next_flag();
            assert_eq!(old_flag, new_shorts.next_flag(), "short flag {bytes:?}");
            if old_flag.is_none() {
                break;
            }
        }
    }
}

fn enumerate(prefix: &mut Vec<u8>, remaining: usize) -> usize {
    const ALPHABET: &[u8] = b"-=0.1eE+z\0\x80\xff";
    compare(prefix);
    let mut cases = 1;
    if remaining > 0 {
        for byte in ALPHABET {
            prefix.push(*byte);
            cases += enumerate(prefix, remaining - 1);
            prefix.pop();
        }
    }
    cases
}

fn main() {
    let mut cases = enumerate(&mut Vec::new(), 5);
    for case in [
        "--ñ=🦀".as_bytes(),
        "--ñ=\0=🦀".as_bytes(),
        "-ñ🦀λ".as_bytes(),
        "-0.012e0123456789".as_bytes(),
        "--".as_bytes(),
        "-".as_bytes(),
        &b"--\xc3\xa9\xff=\xff"[..],
        &b"-\xc3\xa9\xe2\x80"[..],
    ] {
        compare(case);
        cases += 1;
    }
    println!("Matched release lexing observations on {cases} native inputs.");
}
