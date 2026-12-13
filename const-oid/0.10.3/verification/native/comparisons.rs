use const_oid::{Error, ObjectIdentifier as Oid, ObjectIdentifierRef as OidRef};
use std::{
    cmp::Ordering,
    collections::{BTreeSet, hash_map::DefaultHasher},
    hash::{Hash, Hasher},
    process::Command,
};

fn base128(mut value: u64) -> Vec<u8> {
    let mut digits = vec![(value % 128) as u8];
    value /= 128;
    while value != 0 {
        digits.push((value % 128) as u8 | 0x80);
        value /= 128;
    }
    digits.reverse();
    digits
}

fn reference_encoding(arcs: &[u32]) -> Vec<u8> {
    let mut bytes = base128(40 * u64::from(arcs[0]) + u64::from(arcs[1]));
    for &arc in &arcs[2..] {
        bytes.extend(base128(u64::from(arc)));
    }
    bytes
}

#[test]
fn matches_base128_reference_on_supported_roots_and_boundary_arcs() {
    let mut tails = vec![0, 1, u32::MAX];
    for bits in [7, 14, 21, 28] {
        let boundary = 1_u32 << bits;
        tails.extend([boundary - 1, boundary, boundary + 1]);
    }
    let mut state = 0_u32;
    for _ in 0..256 {
        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
        tails.push(state);
    }

    for first in 0..=2 {
        for second in 0..=39 {
            for &tail in &tails {
                let arcs = [first, second, tail, 1];
                let expected = reference_encoding(&arcs);
                let text = format!("{first}.{second}.{tail}.1");
                let oid = Oid::from_arcs(arcs).unwrap();
                assert_eq!(oid.as_bytes(), expected);
                assert_eq!(Oid::new(&text), Ok(oid));
                assert_eq!(Oid::from_bytes(&expected), Ok(oid));
                let borrowed = OidRef::from_bytes(&expected).unwrap();
                assert_eq!(borrowed.arcs().collect::<Vec<_>>(), arcs);
                assert_eq!(borrowed.to_string(), text);
                assert_eq!(borrowed.len(), arcs.len());
                assert_eq!(borrowed.arc(4), None);
                let parent = oid.parent().unwrap();
                assert_eq!(parent.as_bytes(), reference_encoding(&arcs[..3]));
                assert!(oid.starts_with(parent));
                assert_eq!(parent.push_arc(1), Ok(oid));
            }
        }
    }
    println!(
        "Compared {} supported-root OIDs with an independent base-128 encoder",
        120 * tails.len()
    );
}

#[test]
fn validates_malformed_decimal_and_body_overflow_controls() {
    for (input, expected) in [
        ("", Error::Empty),
        ("1", Error::Empty),
        (".1.2", Error::DigitExpected { actual: b'.' }),
        ("1..2", Error::RepeatedDot),
        ("1.2.", Error::TrailingDot),
        ("1.2.+1", Error::DigitExpected { actual: b'+' }),
        ("1.2.4294967296", Error::ArcTooBig),
    ] {
        assert_eq!(Oid::new(input), Err(expected));
    }

    for (input, expected) in [
        (&[][..], Error::Empty),
        (&[0x2a, 0x81], Error::Base128),
        (&[0x2a, 0x90, 0x80, 0x80, 0x80, 0], Error::ArcTooBig),
    ] {
        assert_eq!(OidRef::from_bytes(input), Err(expected));
        assert_eq!(Oid::from_bytes(input), Err(expected));
    }
    assert_eq!(Oid::new("1.2.00001"), Oid::new("1.2.1"));
}

#[test]
fn reproduces_documented_root_subset_and_validity_prose_mismatches() {
    for second in [40, 47, 48, u32::MAX] {
        let arcs = [2, second, 1];
        let expected = Error::ArcInvalid { arc: second };
        assert_eq!(Oid::new(&format!("2.{second}.1")), Err(expected));
        assert_eq!(Oid::from_arcs(arcs), Err(expected));
        assert!(OidRef::from_bytes(&reference_encoding(&arcs)).is_err());
    }

    let two_arcs = Oid::new("1.2").unwrap();
    assert_eq!(Oid::from_arcs([1, 2]), Ok(two_arcs));
    assert_eq!(Oid::from_bytes(&[0x2a]), Ok(two_arcs));
    assert_eq!(two_arcs.len(), 2);
    assert_eq!(Oid::new("1.2.1").unwrap().parent(), Some(two_arcs));

    let mut bytes = reference_encoding(&[1, 2, 0]);
    bytes.resize(Oid::MAX_SIZE, 0);
    let at_limit = Oid::from_bytes(&bytes).unwrap();
    assert_eq!(at_limit.as_bytes().len(), Oid::MAX_SIZE);
    assert_eq!(Oid::from_arcs(at_limit.arcs()), Ok(at_limit));
    assert_eq!(Oid::new(&at_limit.to_string()), Ok(at_limit));
    bytes.push(0);
    assert_eq!(Oid::from_bytes(&bytes), Err(Error::Length));
    assert_eq!(at_limit.push_arc(0), Err(Error::Length));
}

#[test]
fn reproduces_nonminimal_base128_acceptance() {
    let bytes = [0x2a, 0x80, 0x00];
    let expected = [1, 2, 0];
    let borrowed = OidRef::from_bytes(&bytes).unwrap();
    assert_eq!(borrowed.as_bytes(), bytes);
    assert_eq!(borrowed.arcs().collect::<Vec<_>>(), expected);
    let owned = Oid::from_bytes(&bytes).unwrap();
    assert_eq!(owned.as_bytes(), bytes);

    let canonical = Oid::from_arcs(expected).unwrap();
    assert_eq!(canonical.as_bytes(), [0x2a, 0x00]);
    assert_eq!(owned.to_string(), canonical.to_string());
    assert_ne!(owned, canonical);
    assert!(!owned.starts_with(canonical));
    println!("Non-minimal bytes {bytes:02x?} are accepted as {owned}");
}

#[test]
fn reproduces_custom_capacity_length_wrap() {
    let mut bytes = [0; 256];
    bytes[0] = 0x2a;
    let borrowed = OidRef::from_bytes(&bytes).unwrap();
    assert_eq!(borrowed.as_bytes().len(), 256);
    let owned = Oid::<256>::from_bytes_sized(&bytes).unwrap();
    assert!(owned.as_bytes().is_empty());
    assert!(
        Oid::<256>::try_from(borrowed)
            .unwrap()
            .as_bytes()
            .is_empty()
    );

    let control = Oid::<256>::from_bytes_sized(&bytes[..255]).unwrap();
    assert_eq!(control.as_bytes().len(), 255);
    assert!(control.push_arc(0).unwrap().as_bytes().is_empty());
    println!("Owned conversion and push_arc yield an empty encoding at 256 octets");
}

fn hash(key: impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    hasher.finish()
}

#[test]
fn reproduces_borrow_order_and_hash_mismatch() {
    let shorter = Oid::new("1.2.1").unwrap();
    let longer = Oid::new("1.1.1.1").unwrap();
    assert_eq!(shorter.cmp(&longer), Ordering::Less);
    assert_eq!(
        shorter.as_oid_ref().cmp(longer.as_oid_ref()),
        Ordering::Greater
    );
    let set = BTreeSet::from([shorter, longer]);
    assert!(set.contains(&longer));
    assert!(!set.contains(longer.as_oid_ref()));

    let owned_hash = hash(shorter);
    let borrowed_hash = hash(shorter.as_oid_ref());
    assert_ne!(owned_hash, borrowed_hash);
    println!("Owned hash {owned_hash:016x} differs from borrowed hash {borrowed_hash:016x}");
}

#[test]
fn isolated_decimal_parser_child() {
    if std::env::var_os("CONST_OID_PARSER_STACK_CHILD").is_none() {
        return;
    }
    let result = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let input = format!("1.2.{}1", "0".repeat(65536));
            assert_eq!(Oid::new(&input), Oid::new("1.2.1"));
        })
        .unwrap()
        .join();
    assert!(result.is_ok());
}

#[test]
fn observes_decimal_parser_stack_behavior_in_isolated_process() {
    use std::os::unix::process::ExitStatusExt;

    let child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "isolated_decimal_parser_child", "--nocapture"])
        .env("CONST_OID_PARSER_STACK_CHILD", "1")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&child.stderr);
    if cfg!(debug_assertions) {
        assert_eq!(child.status.signal(), Some(6), "{stderr}");
        assert!(stderr.contains("stack overflow"), "{stderr}");
    } else {
        assert!(child.status.success(), "{} {stderr}", child.status);
    }
    println!("Decimal parser child {} ({stderr})", child.status);
}
