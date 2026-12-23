//! Native reproducers for the data-encoding 2.11.1 findings and probes of the
//! documentation claims in the specification. Exits non-zero if any observed
//! behaviour differs from the expectation recorded here. Native evidence only.

use data_encoding::{
    DecodeError, DecodeKind, DecodePartial, Encoding, Specification, BASE32, BASE64, BASE64_MIME,
};

fn check(name: &str, ok: bool, detail: String) -> bool {
    println!("{} {}: {}", if ok { "OBSERVED" } else { "UNEXPECTED" }, name, detail);
    ok
}

fn main() {
    let mut all = true;

    // DE-001: an empty input encodes to "" with BASE64_MIME although the
    // Specification::wrap docs say the output always ends with the separator.
    let empty = BASE64_MIME.encode(b"");
    all &= check("wrap-empty", empty.is_empty() && BASE64_MIME.encode_len(0) == 0,
        format!("BASE64_MIME.encode(b\"\") = {:?}", empty));
    let one = BASE64_MIME.encode(b"a");
    all &= check("wrap-nonempty-ends-with-separator", one.ends_with("\r\n"), format!("{:?}", one));

    // DE-002: Padding is reported at a later position than an earlier invalid symbol.
    let mut buf = [0u8; 3];
    let r = BASE64.decode_mut(b"!===", &mut buf);
    let expect = Err(DecodePartial {
        read: 0, written: 0,
        error: DecodeError { position: 1, kind: DecodeKind::Padding },
    });
    all &= check("padding-before-symbol (BASE64 \"!===\")", r == expect, format!("{:?}", r));
    let r2 = BASE64.decode(b"!===");
    all &= check("padding-before-symbol decode", r2 == Err(DecodeError { position: 1, kind: DecodeKind::Padding }),
        format!("{:?}", r2));
    let mut buf5 = [0u8; 5];
    let r3 = BASE32.decode_mut(b"A!A=====", &mut buf5);
    all &= check("padding-before-symbol (BASE32 \"A!A=====\")",
        matches!(r3, Err(DecodePartial { error: DecodeError { position: 3, kind: DecodeKind::Padding }, .. })),
        format!("{:?}", r3));
    // Control: without a padding-length problem the invalid symbol is reported.
    let r4 = BASE64.decode(b"!AAA");
    all &= check("control symbol (BASE64 \"!AAA\")", r4 == Err(DecodeError { position: 0, kind: DecodeKind::Symbol }),
        format!("{:?}", r4));

    // DE-003: Specification::encoding rejects padding for bit widths 1, 2, 4.
    let mut spec = Specification::new();
    spec.symbols.push_str("0123456789abcdef");
    spec.padding = Some('=');
    let r = spec.encoding();
    all &= check("hex-with-padding rejected", r.is_err(), format!("{:?}", r.map(|_| ()).map_err(|e| e.to_string())));

    // DE-004: wrap width >= 256 or separator >= 256 bytes is rejected.
    let mut spec = Specification::new();
    spec.symbols.push_str("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/");
    spec.wrap.width = 256;
    spec.wrap.separator.push_str("\n");
    let r = spec.encoding();
    all &= check("wrap width 256 rejected", r.is_err(), format!("{:?}", r.map(|_| ()).map_err(|e| e.to_string())));
    let mut spec = Specification::new();
    spec.symbols.push_str("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/");
    spec.wrap.width = 4;
    spec.wrap.separator = "\n".repeat(256);
    let r = spec.encoding();
    all &= check("separator of 256 bytes rejected", r.is_err(), format!("{:?}", r.map(|_| ()).map_err(|e| e.to_string())));

    // DecodePartial::written <= decode_len(read): decode_len(read) is a Result.
    let mut out = [0u8; 6];
    let r = BASE64.decode_mut(b"AAAA!AAA", &mut out);
    if let Err(p) = r {
        let dl = BASE64.decode_len(p.read);
        all &= check("partial written vs decode_len(read)", dl == Ok(p.written) && p.read <= p.error.position,
            format!("{:?}, decode_len(read) = {:?}", p, dl));
    } else {
        all &= check("partial", false, format!("{:?}", r));
    }

    // DE-005: hidden constructor with a non-ASCII symbol table. Release builds return a
    // String that is not UTF-8 (the guard is a debug_assert!); debug builds panic.
    let mut table = vec![0xffu8; 256]; // symbols: not ASCII
    table.extend_from_slice(&[128u8; 256]); // values: all invalid
    table.push(128); // no padding
    table.push(0x10 | 0x08 | 4); // check trailing bits, MSB first, base16
    let enc = Encoding::internal_new(Box::leak(table.into_boxed_slice()));
    let probe = std::panic::catch_unwind(|| std::str::from_utf8(enc.encode(&[0]).as_bytes()).is_err());
    if cfg!(debug_assertions) {
        all &= check("hidden internal_new (debug build panics)", probe.is_err(), format!("{:?}", probe.is_err()));
    } else {
        all &= check("hidden internal_new (release build returns non-UTF-8 String)", matches!(probe, Ok(true)),
            format!("{:?}", probe.ok()));
    }

    if !all {
        std::process::exit(1);
    }
}
