// Arithmetic oracle independent of bitwise packing and ZigZag inversion.
use integer_encoding::VarInt;
use std::convert::TryFrom;

fn check(bytes: &[u8]) {
    let raw = bytes
        .iter()
        .take(10)
        .position(|b| *b < 128)
        .and_then(|last| {
            let x: u128 = bytes[..=last]
                .iter()
                .enumerate()
                .map(|(i, b)| u128::from(*b % 128) * 128u128.pow(i as u32))
                .sum();
            (x <= u128::from(u64::MAX)).then_some((x as i128, last + 1))
        });
    let signed = raw.map(|(x, n)| (if x % 2 == 0 { x / 2 } else { -(x + 1) / 2 }, n));
    macro_rules! compare {
        ($source:expr, $($t:ty),+) => {$(
            assert_eq!(<$t>::decode_var(bytes),
                $source.and_then(|(x,n)| <$t>::try_from(x).ok().map(|v| (v,n))),
                "{} {:?}", stringify!($t), bytes);
        )+};
    }
    compare!(raw, u8, u16, u32, u64, usize);
    compare!(signed, i8, i16, i32, i64, isize);
}

#[test]
fn short_prefixes() {
    check(&[]);
    for x in 0..=255 {
        check(&[x]);
        for y in 0..=255 {
            check(&[x, y]);
        }
    }
}

#[test]
fn every_stop_position_and_tenth_byte() {
    for size in 1..=11 {
        for payload in [128, 129, 191, 254, 255] {
            let mut s = vec![payload; size];
            check(&s);
            for last in 0..=255 {
                s[size - 1] = last;
                check(&s);
                s.extend([0, 255, 1]);
                check(&s);
                s.truncate(size);
            }
        }
    }
}
