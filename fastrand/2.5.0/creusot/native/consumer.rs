use std::ops::Bound::{Excluded, Included, Unbounded};

use adapted::consumer;
use adapted::ranges::{self, RangePlan};
use creusot_std::std::ops::RangeBoundsSpec;
use upstream::Rng;

const SEEDS: [u64; 4] = [0, 1, u64::MAX, 0xd2ca72335593875b];

macro_rules! compare_integer {
    ($integer:ident, $draw:ident) => {{
        fn check<R: RangeBoundsSpec<$integer> + Clone>(range: R) {
            let start = range.start_bound().map(|value| *value);
            let end = range.end_bound().map(|value| *value);
            for seed in SEEDS {
                let mut release = Rng::with_seed(seed);
                let mut draw = Rng::with_seed(seed);
                let input = match ranges::$integer::plan(start, end) {
                    RangePlan::Empty => {
                        assert_eq!(consumer::$integer(&range, 0), None);
                        continue;
                    }
                    RangePlan::Full => draw.$draw(..),
                    RangePlan::Bounded { len, .. } => {
                        assert_eq!(consumer::$integer(&range, len), None);
                        draw.$draw(..len)
                    }
                };
                assert_eq!(
                    consumer::$integer(&range, input),
                    Some(release.$integer(range.clone())),
                    "{} with {start:?} and {end:?}, seed {seed:#x}",
                    stringify!($integer),
                );
                assert_eq!(release.get_seed(), draw.get_seed());
            }
        }

        let min = $integer::MIN;
        let max = $integer::MAX;
        check(..);
        check(min..=max);
        check(min + 1..max);
        check(..min);
        check(..=min);
        check(max..);
        check((Excluded(max), Unbounded));
        check((Excluded(0), Included(max)));
    }};
}

fn compare_unicode() {
    let ranges = [
        (Unbounded, Unbounded),
        (Included('\u{d7ff}'), Included('\u{e000}')),
        (Excluded('\u{d7ff}'), Excluded('\u{e000}')),
        (Included(char::MAX), Unbounded),
        (Excluded(char::MAX), Unbounded),
    ];
    for seed in SEEDS {
        for bounds in ranges {
            let mut release = Rng::with_seed(seed);
            let mut draw = Rng::with_seed(seed);
            if let Some((_, len)) = ranges::unicode::plan(bounds.0, bounds.1) {
                assert_eq!(consumer::unicode(&bounds, len), None);
                assert_eq!(
                    consumer::unicode(&bounds, draw.u32(..len)),
                    Some(release.char(bounds)),
                );
                assert_eq!(release.get_seed(), draw.get_seed());
            } else {
                assert_eq!(consumer::unicode(&bounds, 0), None);
            }
        }
    }
    assert_eq!(consumer::unicode(&('\u{d7ff}'..='\u{e000}'), 1), Some('\u{e000}'));
}

pub fn run() {
    compare_integer!(u8, u32);
    compare_integer!(u16, u32);
    compare_integer!(u32, u32);
    compare_integer!(u64, u64);
    compare_integer!(u128, u128);
    compare_integer!(usize, u64);
    compare_integer!(i8, u32);
    compare_integer!(i16, u32);
    compare_integer!(i32, u32);
    compare_integer!(i64, u64);
    compare_integer!(i128, u128);
    compare_integer!(isize, u64);
    compare_unicode();
}
