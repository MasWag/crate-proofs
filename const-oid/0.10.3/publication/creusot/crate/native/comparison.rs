use const_oid::ObjectIdentifier as Release;
use const_oid_creusot::ObjectIdentifier as Adapter;
use std::fmt::Debug;

fn observe<T, E: Debug>(
    value: Result<T, E>,
    bytes: impl FnOnce(T) -> Vec<u8>,
) -> Result<Vec<u8>, String> {
    value.map(bytes).map_err(|err| format!("{err:?}"))
}

fn text_case(input: &str) {
    let release = observe(Release::new(input), |x| x.as_bytes().to_vec());
    let adapter = observe(Adapter::new(input), |x| x.as_bytes().to_vec());
    assert_eq!(adapter, release, "{input:?}");
    assert_eq!(
        observe(input.parse::<Adapter>(), |x| x.as_bytes().to_vec()),
        observe(input.parse::<Release>(), |x| x.as_bytes().to_vec()),
        "FromStr {input:?}"
    );
    if release.is_ok() {
        assert_eq!(
            Adapter::new_unwrap(input).as_bytes(),
            Release::new_unwrap(input).as_bytes()
        );
    }
}

fn arcs_case(input: &[u32]) {
    let release = observe(Release::from_arcs(input.iter().copied()), |x| {
        x.as_bytes().to_vec()
    });
    let adapter = observe(Adapter::from_arc_slice(input), |x| x.as_bytes().to_vec());
    assert_eq!(adapter, release, "{input:?}");
}

fn bytes_case<const N: usize>(input: &[u8]) {
    let via_release = <&const_oid::ObjectIdentifierRef>::try_from(input);
    let via_adapter = const_oid_creusot::decoder::ValidatedBytes::try_from(input);
    assert_eq!(
        observe(via_adapter, |oid| AsRef::<[u8]>::as_ref(&oid).to_vec()),
        observe(via_release, |oid| AsRef::<[u8]>::as_ref(oid).to_vec()),
        "borrowed TryFrom/AsRef, bytes={input:?}"
    );
    assert_eq!(
        observe(Adapter::try_from(input), |oid| AsRef::<[u8]>::as_ref(&oid)
            .to_vec()),
        observe(Release::try_from(input), |oid| AsRef::<[u8]>::as_ref(&oid)
            .to_vec()),
        "owned TryFrom/AsRef, bytes={input:?}"
    );
    let borrowed_release = const_oid::ObjectIdentifierRef::from_bytes(input);
    let borrowed_adapter = const_oid_creusot::decoder::ValidatedBytes::from_bytes(input);
    if let (Ok(release), Ok(adapter)) = (&borrowed_release, &borrowed_adapter) {
        let len = release.len();
        assert_eq!(adapter.len(), len);
        for index in [0, 1, 2, len - 1, len, usize::MAX] {
            assert_eq!(
                adapter.arc(index),
                release.arc(index),
                "index={index}, bytes={input:?}"
            );
        }
    }
    assert_eq!(
        observe(borrowed_adapter, |x| x.as_bytes().to_vec()),
        observe(borrowed_release, |x| x.as_bytes().to_vec()),
        "borrowed bytes={input:?}"
    );
    let release = Release::<N>::from_bytes_sized(input);
    let adapter = Adapter::<N>::from_bytes_sized(input);
    assert_eq!(
        observe(adapter, |x| x.as_bytes().to_vec()),
        observe(release, |x| x.as_bytes().to_vec()),
        "N={N}, bytes={input:?}"
    );
    if let (Ok(release), Ok(adapter)) = (release, adapter) {
        for arc in [0, 127, 128, 16384, u32::MAX] {
            assert_eq!(
                observe(adapter.push_arc(arc), |x| x.as_bytes().to_vec()),
                observe(release.push_arc(arc), |x| x.as_bytes().to_vec()),
                "N={N}, bytes={input:?}, appended={arc}"
            );
        }
    }
}

#[test]
fn dotted_first_error_order_and_ascii_grammar() {
    for s in [
        "",
        "1",
        "1.",
        ".1",
        "3.",
        "3.x",
        "1..",
        "1.40.",
        "2.40",
        "2.39.4294967295",
        "2.39.4294967296",
        "2.39.42949672960x",
        "é",
        "1.2.é",
        "00.039.000000000001",
        "1.2.1.",
    ] {
        text_case(s);
    }
    for invalid in ["", "3", "1..2", "2.39.4294967296", "x", "1.2."] {
        assert!(std::panic::catch_unwind(|| Release::new_unwrap(invalid)).is_err());
        assert!(std::panic::catch_unwind(|| Adapter::new_unwrap(invalid)).is_err());
    }
    let mut frontier = vec![String::new()];
    for _ in 0..6 {
        let mut next = Vec::new();
        for prefix in frontier {
            for byte in ['.', '0', '2', '3', 'x'] {
                let mut text = prefix.clone();
                text.push(byte);
                text_case(&text);
                next.push(text);
            }
        }
        frontier = next;
    }
    let full = format!("1.2{}", ".0".repeat(38));
    for suffix in ["", ".0", ".0.", ".0.x", ".", ".4294967296"] {
        text_case(&format!("{full}{suffix}"));
    }
}

#[test]
fn arc_streams_and_canonical_octets() {
    for a in [0, 1, 2, 3, u32::MAX] {
        arcs_case(&[]);
        arcs_case(&[a]);
        for b in [0, 1, 39, 40, u32::MAX] {
            for tail in [
                0,
                127,
                128,
                16383,
                16384,
                2097151,
                2097152,
                268435455,
                268435456,
                u32::MAX,
            ] {
                arcs_case(&[a, b, tail]);
                text_case(&format!("{a}.{b}.{tail}"));
            }
        }
    }
    for n in 37..=41 {
        arcs_case(&vec![0; n + 2]);
    }
}

#[test]
fn byte_validation_capacity_and_stored_length() {
    for root in 0..=255 {
        bytes_case::<39>(&[root]);
        for tail in 0..=255 {
            bytes_case::<39>(&[root, tail]);
        }
    }
    for prefix in [0x80, 0x8f, 0x90, 0xff] {
        for terminator in [0, 127, 128, 255] {
            bytes_case::<1>(&[42, prefix, 255, 255, 255, terminator]);
            bytes_case::<256>(&[42, prefix, 255, 255, 255, terminator]);
        }
    }
    for len in [0, 1, 2, 38, 39, 40, 254, 255, 256, 257, 510, 511, 512] {
        let mut bytes = vec![0; len];
        bytes_case::<0>(&bytes);
        bytes_case::<39>(&bytes);
        bytes_case::<256>(&bytes);
        bytes_case::<512>(&bytes);
        if len > 1 {
            bytes[1..].fill(128);
            bytes_case::<512>(&bytes);
            bytes[len - 1] = 0;
            bytes_case::<512>(&bytes);
        }
    }
}

#[test]
fn parent_reencodes_remaining_arcs() {
    for (bytes, expected) in [
        (&[42][..], None),
        (&[42, 0][..], Some(&[42][..])),
        (&[42, 128, 0, 1][..], Some(&[42, 0][..])),
        (&[42, 128, 129, 0, 1][..], Some(&[42, 129, 0][..])),
        (&[119, 0, 128, 1, 2][..], Some(&[119, 0, 1][..])),
        (
            &[0, 143, 255, 255, 255, 127, 0][..],
            Some(&[0, 143, 255, 255, 255, 127][..]),
        ),
    ] {
        let release = Release::from_bytes(bytes).unwrap().parent();
        let adapter = Adapter::from_bytes(bytes).unwrap().parent();
        assert_eq!(
            release.as_ref().map(|oid| oid.as_bytes()),
            expected,
            "release {bytes:?}"
        );
        assert_eq!(
            adapter.as_ref().map(|oid| oid.as_bytes()),
            expected,
            "adapter {bytes:?}"
        );
    }
}
