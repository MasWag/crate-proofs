use untrusted::{Input, Reader, EndOfInput, read_all_optional};

#[test]
fn boundaries() {
    let input = Input::from(b"xyz");
    for start in 0..=3 {
        for k in [0,1,2,3,4,usize::MAX-1,usize::MAX] {
            let mut reader = Reader::new(input);
            reader.skip(start).unwrap();
            let expected = b"xyz"[start..].get(..k).ok_or(EndOfInput);
            assert_eq!(reader.read_bytes(k).map(|s| s.as_slice_less_safe()), expected);
            let pos = start + expected.map_or(0, |s| s.len());
            assert_eq!(reader.read_bytes_to_end().as_slice_less_safe(), &b"xyz"[pos..]);
            assert_eq!(reader.read_byte(), Err(EndOfInput));
            assert!(reader.at_end());
        }
    }
}

#[test]
fn callbacks() {
    let i = Input::from(b"xyz");
    assert_eq!(i.read_all(1, |_| Ok(())), Err(1));
    assert_eq!(i.read_all(1, |_| Err::<(), _>(2)), Err(2));
    assert_eq!(read_all_optional(None, 1, |r| Ok(r.is_none())), Ok(true));
    assert_eq!(read_all_optional(Some(i), 1, |r| Ok(r.unwrap().skip_to_end())), Ok(()));
    let mut r = Reader::new(i);
    r.skip(1).unwrap();
    let (s, b) = r.read_partial(|r| r.read_byte()).unwrap();
    assert_eq!(s.as_slice_less_safe(), b"y");
    assert_eq!(b, b'y');
    assert!(r.peek(b'z'));
}
