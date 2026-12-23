use bytesize::ByteSize as Proof;
use release_bytesize::ByteSize as Release;

fn main() {
    let m = u64::MAX;
    let values = [0, 1, 2, 3, 999, 1000, 1024, m / 2, m / 2 + 1, m - 1, m];
    for x in values {
        let a = Proof::b(x);
        let b = Release::b(x);
        assert_eq!(a.as_u64(), b.as_u64());
        assert_eq!(a.is_zero(), b.is_zero());
        for y in values {
            let p = Proof::b(y);
            let r = Release::b(y);
            assert_eq!(a.saturating_mul(y).0, b.saturating_mul(y).0);
            assert_eq!(a.saturating_add(p).0, b.saturating_add(r).0);
            assert_eq!(a.saturating_sub(p).0, b.saturating_sub(r).0);
            assert_eq!(a.checked_mul(y).map(|v| v.0), b.checked_mul(y).map(|v| v.0));
            assert_eq!(a.checked_div(y).map(|v| v.0), b.checked_div(y).map(|v| v.0));
            assert_eq!(a.checked_add(p).map(|v| v.0), b.checked_add(r).map(|v| v.0));
            assert_eq!(a.checked_sub(p).map(|v| v.0), b.checked_sub(r).map(|v| v.0));
        }
    }
    macro_rules! check_unit {
        ($unit:ident, $name:ident) => {{
            let u = bytesize::Unit::$unit;
            let v = release_bytesize::Unit::$unit;
            assert_eq!(u.bytes(), v.bytes());
            assert_eq!(u.symbol(), v.symbol());
            let limit = m / u.bytes();
            for n in [0, 1, limit] {
                assert_eq!(Proof::$name(n).0, Release::$name(n).0);
                assert_eq!(bytesize::$name(n), release_bytesize::$name(n));
            }
            for n in [limit, limit + 1] {
                assert_eq!(Proof::from_unit_checked(n, u).map(|q| q.0),
                           Release::from_unit_checked(n, v).map(|q| q.0));
            }
        }};
    }
    check_unit!(KiloByte, kb);
    check_unit!(MegaByte, mb);
    check_unit!(GigaByte, gb);
    check_unit!(TeraByte, tb);
    check_unit!(PetaByte, pb);
    check_unit!(ExaByte, eb);
    check_unit!(KibiByte, kib);
    check_unit!(MebiByte, mib);
    check_unit!(GibiByte, gib);
    check_unit!(TebiByte, tib);
    check_unit!(PebiByte, pib);
    check_unit!(ExbiByte, eib);
    assert_eq!(Proof::from_unit_checked(m, bytesize::Unit::Byte).unwrap().0, m);
    println!("Passed 121 arithmetic pairs and unit boundaries");
}
