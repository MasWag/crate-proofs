//! Native reproductions of the humantime 2.4.0 findings.
//!
//! Each test asserts the observed (defective) release behaviour, so a passing
//! run means the counterexample was reproduced. Native observation only; not a
//! formal proof.

fn main() {
    println!("run `cargo test` to reproduce the findings");
}

#[cfg(test)]
mod tests {
    use humantime::{
        format_rfc3339, format_rfc3339_nanos, parse_duration, parse_rfc3339, parse_rfc3339_weak,
        DurationError, TimestampError,
    };
    use std::fmt::Write as _;
    use std::panic::catch_unwind;
    use std::time::{Duration, UNIX_EPOCH};

    // HUMANTIME-001: an exact one-second nanosecond carry at u64::MAX seconds
    // panics inside `Duration::new` instead of returning `NumberOverflow`.
    #[test]
    fn humantime_001_parse_duration_panics_on_exact_carry() {
        for input in [
            "18446744073709551615s 1000000000ns",
            "18446744073709551615s 1000000us",
            "18446744073709551615s 0.5s 0.5s",
            "18446744073709551615s 1000ms",
        ] {
            let result = catch_unwind(|| parse_duration(input));
            assert!(result.is_err(), "{input:?} did not panic");
        }
        // One second less does not panic and sums exactly.
        assert_eq!(
            parse_duration("18446744073709551614s 1000000000ns"),
            Ok(Duration::new(u64::MAX, 0))
        );
    }

    // HUMANTIME-002: bytes after the final `Z` are ignored when the input is at
    // most 25 bytes long (or ends in `Z` for the strict parser).
    #[test]
    fn humantime_002_trailing_bytes_after_z_accepted() {
        let epoch = Ok(UNIX_EPOCH);
        assert_eq!(parse_rfc3339("1970-01-01T00:00:00ZZ"), epoch);
        assert_eq!(parse_rfc3339("1970-01-01T00:00:00Z!!!!Z"), epoch);
        assert_eq!(parse_rfc3339_weak("1970-01-01T00:00:00Zabcd"), epoch);
    }

    // HUMANTIME-003: after a fractional part, the weak parser accepts any
    // six bytes starting with `+` as the zone and treats the time as UTC.
    #[test]
    fn humantime_003_weak_ignores_non_utc_offset_after_fraction() {
        let t = Ok(UNIX_EPOCH + Duration::new(0, 100_000_000));
        assert_eq!(parse_rfc3339_weak("1970-01-01 00:00:00.1+05:00"), t);
        assert_eq!(parse_rfc3339_weak("1970-01-01T00:00:00.1+abcde"), t);
        // The strict parser also accepts an arbitrary `+xxxx` before a final `Z`.
        assert_eq!(parse_rfc3339("1970-01-01T00:00:00.1+0X00Z"), t);
        // Without a fraction the same offset is rejected.
        assert_eq!(
            parse_rfc3339_weak("1970-01-01 00:00:00+05:00"),
            Err(TimestampError::InvalidFormat)
        );
    }

    // HUMANTIME-004: a decimal point with no digits is accepted.
    #[test]
    fn humantime_004_empty_fraction_accepted() {
        assert_eq!(parse_rfc3339("1970-01-01T00:00:00.Z"), Ok(UNIX_EPOCH));
        assert_eq!(parse_rfc3339("1970-01-01T00:00:00.+00:00"), Ok(UNIX_EPOCH));
        assert_eq!(parse_rfc3339_weak("1970-01-01T00:00:00."), Ok(UNIX_EPOCH));
    }

    // HUMANTIME-005: whitespace between digits is skipped, so separate numbers
    // are concatenated into one value.
    #[test]
    fn humantime_005_whitespace_inside_number_concatenates_digits() {
        assert_eq!(parse_duration("1 2s"), Ok(Duration::from_secs(12)));
        assert_eq!(parse_duration("1 000 ms"), Ok(Duration::from_millis(1000)));
        assert_eq!(parse_duration("1. 5s"), Ok(Duration::from_millis(1500)));
    }

    // HUMANTIME-006: fractional values of hours and larger units must be a
    // whole number of seconds, and any fraction of nanoseconds is rejected,
    // even when the value is exactly representable.
    #[test]
    fn humantime_006_representable_fractions_rejected() {
        assert_eq!(parse_duration("0.001h"), Err(DurationError::NumberOverflow));
        assert_eq!(parse_duration("0.06min"), Ok(Duration::from_millis(3600)));
        assert_eq!(parse_duration("1.0001h"), Err(DurationError::NumberOverflow));
        assert_eq!(parse_duration("0.00001d"), Err(DurationError::NumberOverflow));
        assert_eq!(parse_duration("1.0ns"), Err(DurationError::NumberOverflow));
        assert_eq!(parse_duration("1.0us"), Ok(Duration::from_micros(1)));
        // The sum is representable, but the sub-second accumulator overflows.
        assert_eq!(parse_duration("1ns 18446744073709551615ns"), Err(DurationError::NumberOverflow));
        assert!(parse_duration("18446744073709551616ns").is_err());
        // Exact values rejected because of intermediate overflow in the fraction.
        assert_eq!(parse_duration("1.00000000000000000000s"), Err(DurationError::NumberOverflow));
        assert_eq!(parse_duration("0.999999999min"), Err(DurationError::NumberOverflow));
        assert_eq!(parse_duration("1.50000000000s"), Err(DurationError::NumberOverflow));
    }

    // HUMANTIME-007: some error offsets do not point at the offending character.
    #[test]
    fn humantime_007_error_offsets() {
        // '~' is at byte 2; the reported offset is that of the '.'.
        assert_eq!(parse_duration("1.~s"), Err(DurationError::InvalidCharacter(1)));
        // 'x' is at byte 2 (and 4); the offset of the preceding whitespace is reported.
        assert_eq!(parse_duration("  x"), Err(DurationError::NumberExpected(0)));
        assert_eq!(parse_duration("1s  x"), Err(DurationError::NumberExpected(3)));
    }

    // HUMANTIME-008: formatting a valid SystemTime panics in `to_string()` for
    // times before the epoch and from year 10000 on.
    #[test]
    fn humantime_008_rfc3339_display_panics_or_errors() {
        let before = UNIX_EPOCH - Duration::from_secs(1);
        assert!(catch_unwind(|| format_rfc3339(before).to_string()).is_err());
        let y10k = UNIX_EPOCH + Duration::from_secs(253_402_300_800);
        let mut out = String::new();
        assert!(write!(out, "{}", format_rfc3339_nanos(y10k)).is_err());
        assert!(catch_unwind(|| format_rfc3339(y10k).to_string()).is_err());
    }

    // HUMANTIME-010: RFC 3339 allows lower-case `t`/`z` and `-00:00` for UTC;
    // both parsers reject them.
    #[test]
    fn humantime_010_rfc3339_utc_forms_rejected() {
        assert_eq!(parse_rfc3339("1970-01-01t00:00:00z"), Err(TimestampError::InvalidFormat));
        assert_eq!(parse_rfc3339("1970-01-01T00:00:00-00:00"), Err(TimestampError::InvalidFormat));
        assert_eq!(parse_rfc3339_weak("1970-01-01t00:00:00Z"), Err(TimestampError::InvalidFormat));
        assert_eq!(parse_rfc3339("1970-01-01T00:00:00Z"), Ok(UNIX_EPOCH));
    }

    // HUMANTIME-009: a leap second `60` is accepted at any time of day and is
    // silently mapped to second 59.
    #[test]
    fn humantime_009_leap_second_anywhere() {
        let t59 = parse_rfc3339("1970-01-01T00:00:59Z");
        assert_eq!(parse_rfc3339("1970-01-01T00:00:60Z"), t59);
        assert_eq!(t59, Ok(UNIX_EPOCH + Duration::from_secs(59)));
    }
}
