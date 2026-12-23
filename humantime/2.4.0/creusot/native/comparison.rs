// Native differential check: the release derives versus the adapted-derive hand-written impls.
// `release` is the unmodified crates.io source; `adapted` is the adapted-derive tree built
// without `cfg(creusot)`. Finite samples only; this is not a proof of equivalence.
use std::time::{Duration as Std, SystemTime, UNIX_EPOCH};

fn durations() -> Vec<Std> {
    let mut v = vec![Std::ZERO, Std::new(0, 1), Std::new(1, 0), Std::new(1, 999_999_999), Std::MAX];
    for s in [0u64, 1, 59, 3600, 86_400, 31_557_600, u64::MAX - 1] {
        for n in [0u32, 1, 500_000_000, 999_999_999] {
            v.push(Std::new(s, n));
        }
    }
    v
}

fn errors_release() -> Vec<release::DurationError> {
    use release::DurationError as E;
    let mut v = vec![E::NumberOverflow, E::Empty];
    for o in [0usize, 1, 7, usize::MAX] {
        v.push(E::InvalidCharacter(o));
        v.push(E::NumberExpected(o));
    }
    for unit in ["", "x", "sec", "µs", "secs"] {
        for (start, end, value) in [(0usize, 0usize, 0u64), (1, 4, 12), (1, 4, 13), (2, 4, 12)] {
            v.push(E::UnknownUnit { start, end, unit: unit.to_owned(), value });
        }
    }
    v
}

fn errors_adapted() -> Vec<adapted::DurationError> {
    use adapted::DurationError as E;
    let mut v = vec![E::NumberOverflow, E::Empty];
    for o in [0usize, 1, 7, usize::MAX] {
        v.push(E::InvalidCharacter(o));
        v.push(E::NumberExpected(o));
    }
    for unit in ["", "x", "sec", "µs", "secs"] {
        for (start, end, value) in [(0usize, 0usize, 0u64), (1, 4, 12), (1, 4, 13), (2, 4, 12)] {
            v.push(E::UnknownUnit { start, end, unit: unit.to_owned(), value });
        }
    }
    v
}

fn main() {
    let mut checks = 0u64;
    // DurationError: PartialEq and Clone.
    let (r, a) = (errors_release(), errors_adapted());
    assert_eq!(r.len(), a.len());
    for i in 0..r.len() {
        assert_eq!(format!("{:?}", r[i]), format!("{:?}", a[i]));
        assert_eq!(format!("{:?}", r[i].clone()), format!("{:?}", a[i].clone()));
        assert!(a[i].clone() == a[i]);
        for j in 0..r.len() {
            assert_eq!(r[i] == r[j], a[i] == a[j], "eq {:?} {:?}", r[i], r[j]);
            assert_eq!(r[i] != r[j], a[i] != a[j]);
            checks += 2;
        }
    }
    // humantime::Duration: Clone, PartialEq, PartialOrd, Ord, Default.
    let ds = durations();
    assert_eq!(Std::from(release::Duration::default()), Std::from(adapted::Duration::default()));
    for &x in &ds {
        let (rx, ax) = (release::Duration::from(x), adapted::Duration::from(x));
        assert_eq!(Std::from(rx.clone()), Std::from(ax.clone()));
        for &y in &ds {
            let (ry, ay) = (release::Duration::from(y), adapted::Duration::from(y));
            assert_eq!(rx == ry, ax == ay);
            assert_eq!(rx.partial_cmp(&ry), ax.partial_cmp(&ay));
            assert_eq!(rx.cmp(&ry), ax.cmp(&ay));
            assert_eq!((rx < ry, rx <= ry, rx > ry, rx >= ry), (ax < ay, ax <= ay, ax > ay, ax >= ay));
            assert_eq!(rx.max(ry).as_nanos(), ax.max(ay).as_nanos());
            checks += 5;
        }
        // FormattedDuration: Clone and get_ref.
        let (rf, af) = (release::format_duration(x), adapted::format_duration(x));
        assert_eq!(*rf.clone().get_ref(), *af.clone().get_ref());
        assert_eq!(rf.clone().to_string(), af.clone().to_string());
        checks += 2;
    }
    // Timestamp and Rfc3339Timestamp: Clone (and the unchanged derived comparisons).
    let times: Vec<SystemTime> = [0u64, 1, 951_782_400, 253_402_300_799]
        .iter()
        .flat_map(|&s| [0u32, 1, 123_456_789].map(move |n| UNIX_EPOCH + Std::new(s, n)))
        .collect();
    for &t in &times {
        let (rt, at) = (release::Timestamp::from(t), adapted::Timestamp::from(t));
        assert_eq!(SystemTime::from(rt.clone()), SystemTime::from(at.clone()));
        let fr: [fn(SystemTime) -> release::Rfc3339Timestamp; 5] = [
            release::format_rfc3339, release::format_rfc3339_seconds, release::format_rfc3339_millis,
            release::format_rfc3339_micros, release::format_rfc3339_nanos,
        ];
        let fa: [fn(SystemTime) -> adapted::Rfc3339Timestamp; 5] = [
            adapted::format_rfc3339, adapted::format_rfc3339_seconds, adapted::format_rfc3339_millis,
            adapted::format_rfc3339_micros, adapted::format_rfc3339_nanos,
        ];
        for k in 0..5 {
            let (r, a) = (fr[k](t), fa[k](t));
            assert_eq!(r.clone().to_string(), a.clone().to_string());
            assert_eq!(*r.clone().get_ref(), *a.clone().get_ref());
            assert_eq!(format!("{:?}", r.clone()), format!("{:?}", a.clone()));
            checks += 3;
        }
        for &u in &times {
            let (ru, au) = (release::Timestamp::from(u), adapted::Timestamp::from(u));
            assert_eq!((rt == ru, rt.cmp(&ru)), (at == au, at.cmp(&au)));
            checks += 1;
        }
    }
    println!("adapted-derive comparison passed: {checks} checks");
}
