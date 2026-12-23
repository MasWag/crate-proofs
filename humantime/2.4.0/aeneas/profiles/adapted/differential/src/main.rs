//! Differential comparison of humantime 2.4.0 release APIs with the adapted
//! byte-slice bodies of the Aeneas `adapted` profile.
//!
//! Complete results are compared, including every error field and whether the
//! call panics. Agreement on these finite inputs is evidence for the
//! release-correspondence obligations, not a proof of equivalence.

use humantime::adapted::*;
use humantime::{
    format_rfc3339, format_rfc3339_micros, format_rfc3339_millis, format_rfc3339_nanos,
    format_rfc3339_seconds, format_duration, parse_duration, parse_rfc3339, parse_rfc3339_weak, DurationError,
    TimestampError,
};
use std::fmt::Write as _;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// Deterministic xorshift generator (no external dependency).
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

#[derive(Debug, PartialEq)]
enum DurOutcome {
    Ok(u64, u32),
    Err(ErrorAdapted),
    Panic,
}

fn release_duration(s: &str) -> DurOutcome {
    match catch_unwind(AssertUnwindSafe(|| parse_duration(s))) {
        Err(_) => DurOutcome::Panic,
        Ok(Ok(d)) => DurOutcome::Ok(d.as_secs(), d.subsec_nanos()),
        Ok(Err(e)) => DurOutcome::Err(match e {
            DurationError::InvalidCharacter(o) => ErrorAdapted::InvalidCharacter(o),
            DurationError::NumberExpected(o) => ErrorAdapted::NumberExpected(o),
            DurationError::UnknownUnit { start, end, unit, value } => ErrorAdapted::UnknownUnit {
                start,
                end,
                unit: unit.into_bytes(),
                value,
            },
            DurationError::NumberOverflow => ErrorAdapted::NumberOverflow,
            DurationError::Empty => ErrorAdapted::Empty,
        }),
    }
}

fn adapted_duration(s: &str) -> DurOutcome {
    match catch_unwind(AssertUnwindSafe(|| parse_duration_adapted(s.as_bytes()))) {
        Err(_) => DurOutcome::Panic,
        Ok(Ok(d)) => DurOutcome::Ok(d.secs, d.nanos),
        Ok(Err(e)) => DurOutcome::Err(e),
    }
}

#[derive(Debug, PartialEq)]
enum TsOutcome {
    Ok(u64, u32),
    Err(TimestampError),
    Panic,
}

fn release_ts(f: fn(&str) -> Result<SystemTime, TimestampError>, s: &str) -> TsOutcome {
    match catch_unwind(AssertUnwindSafe(|| f(s))) {
        Err(_) => TsOutcome::Panic,
        Ok(Ok(t)) => {
            let d = t.duration_since(UNIX_EPOCH).expect("parsed times are after the epoch");
            TsOutcome::Ok(d.as_secs(), d.subsec_nanos())
        }
        Ok(Err(e)) => TsOutcome::Err(e),
    }
}

fn adapted_ts(f: fn(&[u8]) -> Result<DurationAdapted, TimestampError>, s: &[u8]) -> TsOutcome {
    match catch_unwind(AssertUnwindSafe(|| f(s))) {
        Err(_) => TsOutcome::Panic,
        Ok(Ok(d)) => TsOutcome::Ok(d.secs, d.nanos),
        Ok(Err(e)) => TsOutcome::Err(e),
    }
}

#[derive(Default)]
struct Counts {
    duration: u64,
    timestamp: u64,
    format: u64,
    chars: u64,
    mismatches: u64,
}

fn check_duration(c: &mut Counts, s: &str) {
    c.duration += 1;
    let r = release_duration(s);
    let a = adapted_duration(s);
    let w = catch_unwind(AssertUnwindSafe(|| duration_from_str_adapted(s.as_bytes())));
    let w = match w {
        Err(_) => DurOutcome::Panic,
        Ok(Ok(d)) => DurOutcome::Ok(d.secs, d.nanos),
        Ok(Err(e)) => DurOutcome::Err(e),
    };
    let fs = match catch_unwind(AssertUnwindSafe(|| s.parse::<humantime::Duration>())) {
        Err(_) => DurOutcome::Panic,
        Ok(Ok(d)) => DurOutcome::Ok(d.as_secs(), d.subsec_nanos()),
        Ok(Err(_)) => match &r {
            DurOutcome::Err(e) => DurOutcome::Err(e.clone()),
            _ => DurOutcome::Panic,
        },
    };
    if r != a || a != w || fs != r {
        c.mismatches += 1;
        if c.mismatches < 20 {
            println!("MISMATCH duration {s:?}: release {r:?} adapted {a:?} from_str {w:?}/{fs:?}");
        }
    }
}

fn check_timestamp(c: &mut Counts, s: &[u8]) {
    let Ok(st) = std::str::from_utf8(s) else { return };
    c.timestamp += 1;
    let pairs: [(fn(&str) -> Result<SystemTime, TimestampError>, fn(&[u8]) -> Result<DurationAdapted, TimestampError>); 3] = [
        (parse_rfc3339, parse_rfc3339_adapted),
        (parse_rfc3339_weak, parse_rfc3339_weak_adapted),
        (parse_rfc3339_weak, timestamp_from_str_adapted),
    ];
    for (rf, af) in pairs {
        let r = release_ts(rf, st);
        let a = adapted_ts(af, s);
        if r != a {
            c.mismatches += 1;
            if c.mismatches < 20 {
                println!("MISMATCH timestamp {st:?}: release {r:?} adapted {a:?}");
            }
        }
    }
    let fs = match catch_unwind(AssertUnwindSafe(|| st.parse::<humantime::Timestamp>())) {
        Err(_) => TsOutcome::Panic,
        Ok(Ok(t)) => {
            let d = SystemTime::from(t).duration_since(UNIX_EPOCH).unwrap();
            TsOutcome::Ok(d.as_secs(), d.subsec_nanos())
        }
        Ok(Err(e)) => TsOutcome::Err(e),
    };
    if fs != release_ts(parse_rfc3339_weak, st) {
        c.mismatches += 1;
    }
}

fn check_format(c: &mut Counts, secs: u64, nanos: u32) {
    let t = UNIX_EPOCH + Duration::new(secs, nanos);
    let formatters: [fn(SystemTime) -> humantime::Rfc3339Timestamp; 5] = [
        format_rfc3339,
        format_rfc3339_seconds,
        format_rfc3339_millis,
        format_rfc3339_micros,
        format_rfc3339_nanos,
    ];
    for (code, f) in formatters.iter().enumerate() {
        c.format += 1;
        let mut out = String::new();
        let release = match write!(out, "{}", f(t)) {
            Ok(()) => Some(out.into_bytes()),
            Err(_) => None,
        };
        let adapted = format_rfc3339_adapted(secs, nanos, code as u8).map(|(buf, off)| buf[..=off].to_vec());
        if release != adapted {
            c.mismatches += 1;
            if c.mismatches < 20 {
                println!("MISMATCH format secs={secs} nanos={nanos} code={code}: {release:?} vs {adapted:?}");
            }
        }
    }
}

const ALPHABET: [char; 18] = [
    '0', '1', '9', '.', ' ', 's', 'm', 'n', 'h', 'M', 'µ', 'x', '~', '\u{3000}', '\u{85}', '\t', 'é', 'y',
];

fn all_strings(max_len: usize, mut f: impl FnMut(&str)) {
    let mut idx: Vec<usize> = Vec::new();
    let mut buf = String::new();
    loop {
        buf.clear();
        buf.extend(idx.iter().map(|&i| ALPHABET[i]));
        f(&buf);
        // increment
        let mut k = 0;
        loop {
            if k == idx.len() {
                if idx.len() == max_len {
                    return;
                }
                idx.push(0);
                for v in idx.iter_mut() {
                    *v = 0;
                }
                break;
            }
            idx[k] += 1;
            if idx[k] < ALPHABET.len() {
                break;
            }
            idx[k] = 0;
            k += 1;
        }
    }
}

const UNITS: [&str; 44] = [
    "nanos", "nsec", "ns", "usec", "us", "µs", "millis", "msec", "ms", "seconds", "second", "secs", "sec",
    "s", "minutes", "minute", "min", "mins", "m", "hours", "hour", "hr", "hrs", "h", "days", "day", "d",
    "weeks", "week", "wk", "wks", "w", "months", "month", "M", "years", "year", "yr", "yrs", "y", "nights",
    "", "sµ", "Ns",
];

fn random_duration(rng: &mut Rng) -> String {
    let mut s = String::new();
    let spans = 1 + rng.below(4);
    for _ in 0..spans {
        if rng.below(4) == 0 {
            s.push_str([" ", "  ", "\t", "\u{3000}"][rng.below(4) as usize]);
        }
        let width = if rng.below(5) == 0 { 22 } else { 5 };
        let digits = 1 + rng.below(width);
        for _ in 0..digits {
            s.push(char::from(b'0' + rng.below(10) as u8));
        }
        if rng.below(3) == 0 {
            s.push('.');
            for _ in 0..rng.below(12) {
                s.push(char::from(b'0' + rng.below(10) as u8));
            }
        }
        if rng.below(6) == 0 {
            s.push(' ');
        }
        s.push_str(UNITS[rng.below(UNITS.len() as u64) as usize]);
        if rng.below(30) == 0 {
            s.push(['~', '-', 'é', ','][rng.below(4) as usize]);
        }
        if rng.below(2) == 0 {
            s.push(' ');
        }
    }
    s
}

fn main() {
    let mut c = Counts::default();

    // Character classification and UTF-8 decoding.
    for cp in 0..=0x10FFFFu32 {
        if let Some(ch) = char::from_u32(cp) {
            c.chars += 1;
            if ch.is_whitespace() != is_whitespace_adapted(cp) {
                c.mismatches += 1;
                println!("MISMATCH is_whitespace U+{cp:04X}");
            }
            let mut b = [0u8; 4];
            let enc = ch.encode_utf8(&mut b).as_bytes();
            if next_char_adapted(enc, 0) != Some((cp, enc.len())) {
                c.mismatches += 1;
                println!("MISMATCH decode U+{cp:04X}");
            }
        }
    }

    // Durations: exhaustive short strings, random span lists, edge cases.
    all_strings(5, |s| check_duration(&mut c, s));
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    for _ in 0..400_000 {
        let s = random_duration(&mut rng);
        check_duration(&mut c, &s);
    }
    for s in [
        "", "0", "00", " 0", "0 ", "18446744073709551615s", "18446744073709551616s",
        "18446744073709551615s 1000000000ns", "18446744073709551615s 999999999ns 1ns",
        "18446744073709551615s 0.5s 0.5s", "18446744073709551614s 1000000000ns",
        "1ns 18446744073709551615ns", "18446744073709551615ns", "584942417355y", "1.0ns", "1.~s",
        "1 2s", "0.001h", "1.0001h", "1.5h", "  x", "1s  x", "1Nå", "1.", "1.s", "1..s", ".1s",
        "0.00000000000000000001s", "1.00000000000000000000s", "17.5nsec", "1µs", "1 µs", "1\u{3000}s",
    ] {
        check_duration(&mut c, s);
    }

    // Timestamps: valid strings around many dates, then byte mutations.
    let bytes: &[u8] = b"0123456789-T :.Z+zt x\xff";
    for i in 0..200_000u64 {
        let secs = rng.below(253_402_300_800);
        let nanos = rng.below(1_000_000_000) as u32;
        let mut base = format_rfc3339_nanos(UNIX_EPOCH + Duration::new(secs, nanos)).to_string().into_bytes();
        match i % 6 {
            0 => {}
            1 => {
                base.truncate(19 + rng.below(11) as usize);
                if rng.below(2) == 0 {
                    base.push(b'Z');
                }
            }
            2 => {
                base.truncate(19);
                base.extend_from_slice(b"+00:00");
            }
            3 => {
                base.truncate(20 + rng.below(10) as usize);
                base.extend_from_slice([&b"+00:00"[..], b"+05:30", b"Z", b"ZZ", b"z", b""][rng.below(6) as usize]);
            }
            _ => {
                for _ in 0..1 + rng.below(3) {
                    let p = rng.below(base.len() as u64 + 1) as usize;
                    let b = bytes[rng.below(bytes.len() as u64) as usize];
                    match rng.below(3) {
                        0 if p < base.len() => base[p] = b,
                        1 => base.insert(p, b),
                        _ if p < base.len() => {
                            base.remove(p);
                        }
                        _ => {}
                    }
                }
            }
        }
        if rng.below(4) == 0 && base.len() > 10 {
            base[10] = b' ';
        }
        check_timestamp(&mut c, &base);
    }
    for s in [
        "1970-01-01T00:00:00Z", "1970-01-01T00:00:00ZZ", "1970-01-01T00:00:00Z1234Z", "1970-01-01T00:00:00.Z",
        "1970-01-01 00:00:00.1+05:00", "1969-12-31T23:59:59Z", "9999-12-31T23:59:60Z", "2000-02-29T00:00:00Z",
        "1900-02-29T00:00:00Z", "2100-02-29T00:00:00Z", "2016-12-31T23:59:60Z", "", "1970-01-01T00:00:0",
        "1970-01-01T00:00:00.1234567891234Z",
    ] {
        check_timestamp(&mut c, s.as_bytes());
    }

    // Formatting: every day start and a random second of every day, random nanos.
    let mut day = 0u64;
    while day * 86_400 < 253_402_300_800 + 86_400 * 2 {
        check_format(&mut c, day * 86_400, 0);
        let s = day * 86_400 + rng.below(86_400);
        check_format(&mut c, s, rng.below(1_000_000_000) as u32);
        day += 1;
    }
    for secs in [0, 1, 59, 60, 86_399, 86_400, 951_782_400, 253_402_300_799, 253_402_300_800, u64::MAX / 2] {
        for nanos in [0, 1, 999_999_999, 123_456_789, 100_000_000] {
            check_format(&mut c, secs, nanos);
        }
    }

    // format_duration: release Display text vs the adapted byte rendering.
    let mut fd = 0u64;
    let mut check_fd = |c: &mut Counts, secs: u64, nanos: u32| {
        fd += 1;
        let release = format_duration(Duration::new(secs, nanos)).to_string().into_bytes();
        let adapted = format_duration_adapted(secs, nanos, cfg!(feature = "mu"));
        if release != adapted {
            c.mismatches += 1;
            if c.mismatches < 20 {
                println!("MISMATCH format_duration {secs} {nanos}: {release:?} vs {adapted:?}");
            }
        }
    };
    for secs in [0u64, 1, 59, 60, 61, 3599, 3600, 86_399, 86_400, 2_630_015, 2_630_016, 31_557_599, 31_557_600,
                 63_115_200, u64::MAX, u64::MAX - 1] {
        for nanos in [0u32, 1, 999, 1000, 1001, 999_999, 1_000_000, 999_999_999, 123_456_789] {
            check_fd(&mut c, secs, nanos);
        }
    }
    for _ in 0..1_000_000 {
        let secs = match rng.below(3) { 0 => rng.below(100_000), 1 => rng.below(253_402_300_800), _ => rng.next() };
        let nanos = match rng.below(3) { 0 => 0, 1 => rng.below(1000) as u32, _ => rng.below(1_000_000_000) as u32 };
        check_fd(&mut c, secs, nanos);
    }
    println!("compared {fd} format_duration calls (mu = {})", cfg!(feature = "mu"));

    println!(
        "compared: {} chars, {} duration inputs, {} timestamp inputs, {} format calls",
        c.chars, c.duration, c.timestamp, c.format
    );
    if c.mismatches == 0 {
        println!("all compared results agree");
    } else {
        println!("{} mismatches", c.mismatches);
        std::process::exit(1);
    }
}
