use adapted::ranges::{self, RangePlan};
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::panic::{catch_unwind, AssertUnwindSafe};
use upstream::Rng;

const SEEDS: [u64; 6] = [0, 1, 2, u64::MAX, 0xd2ca72335593875b, 0x4d595df4d0f33173];

macro_rules! compare_integer {
    ($integer:ident, $draw:ident) => {{
        let min = $integer::MIN;
        let max = $integer::MAX;
        let bounds = [
            Unbounded,
            Included(min),
            Excluded(min),
            Included(min + 1),
            Excluded(min + 1),
            Included(0),
            Excluded(0),
            Included(1),
            Excluded(1),
            Included(max - 1),
            Excluded(max - 1),
            Included(max),
            Excluded(max),
        ];
        for seed in SEEDS {
            for start in bounds {
                for end in bounds {
                    let mut release = Rng::with_seed(seed);
                    let mut draw = Rng::with_seed(seed);
                    let selected = match ranges::$integer::plan(start, end) {
                        RangePlan::Empty => None,
                        RangePlan::Full => Some(ranges::$integer::full(draw.$draw(..))),
                        RangePlan::Bounded { low, len } => {
                            assert!(len > 0);
                            let index = draw.$draw(..len);
                            Some(ranges::$integer::bounded(low, index))
                        }
                    };
                    let actual = catch_unwind(AssertUnwindSafe(|| release.$integer((start, end))));
                    assert_eq!(
                        actual.ok(),
                        selected,
                        "{} with {start:?} and {end:?}, seed {seed:#x}",
                        stringify!($integer),
                    );
                    assert_eq!(release.get_seed(), draw.get_seed());
                }
            }
        }
    }};
}

fn compare_unicode() {
    let bounds = [
        Unbounded,
        Included('\0'),
        Excluded('\0'),
        Included('a'),
        Excluded('a'),
        Included('\u{d7fe}'),
        Excluded('\u{d7fe}'),
        Included('\u{d7ff}'),
        Excluded('\u{d7ff}'),
        Included('\u{e000}'),
        Excluded('\u{e000}'),
        Included('\u{e001}'),
        Excluded('\u{e001}'),
        Included(char::MAX),
        Excluded(char::MAX),
    ];
    for seed in SEEDS {
        for start in bounds {
            for end in bounds {
                let mut release = Rng::with_seed(seed);
                let mut draw = Rng::with_seed(seed);
                let selected = ranges::unicode::plan(start, end)
                    .map(|(low, len)| ranges::unicode::bounded(low, draw.u32(..len)));
                let actual = catch_unwind(AssertUnwindSafe(|| release.char((start, end))));
                assert_eq!(
                    actual.ok(),
                    selected,
                    "{start:?} and {end:?}, seed {seed:#x}"
                );
                assert_eq!(release.get_seed(), draw.get_seed());
            }
        }
    }
}

fn compare_digit_and_ascii() {
    for seed in SEEDS {
        let mut release = Rng::with_seed(seed);
        let mut draw = Rng::with_seed(seed);
        for base in (0..=37).chain([u32::MAX]) {
            for _ in 0..32 {
                let selected = ranges::digit_len(base).map(|len| ranges::digit(draw.u32(..len)));
                let actual = catch_unwind(AssertUnwindSafe(|| release.digit(base)));
                assert_eq!(actual.ok(), selected, "base {base}, seed {seed:#x}");
                assert_eq!(release.get_seed(), draw.get_seed());
            }
        }
        for _ in 0..128 {
            assert_eq!(release.bool(), ranges::boolean(draw.u64(..)));
            assert_eq!(release.uppercase(), ranges::uppercase(draw.usize(..26)));
            assert_eq!(release.lowercase(), ranges::lowercase(draw.usize(..26)));
            assert_eq!(release.alphabetic(), ranges::alphabetic(draw.usize(..52)));
            assert_eq!(
                release.alphanumeric(),
                ranges::alphanumeric(draw.usize(..62))
            );
            assert_eq!(release.get_seed(), draw.get_seed());
        }
    }
}

pub fn run() {
    let previous_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let result = catch_unwind(|| {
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
        compare_digit_and_ascii();
    });
    std::panic::set_hook(previous_hook);
    if let Err(failure) = result {
        std::panic::resume_unwind(failure);
    }
    println!("Integer, boolean, digit, ASCII and Unicode adapter comparisons passed");
}
