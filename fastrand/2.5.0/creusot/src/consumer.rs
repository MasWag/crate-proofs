use std::ops::Bound;

use creusot_std::prelude::*;
use creusot_std::std::ops::RangeBoundsSpec;

use crate::ranges::{self, RangePlan};

#[logic(open, inline)]
fn bound_value<T: Copy>(bound: Bound<&T>) -> Bound<T> {
    match bound {
        Bound::Unbounded => Bound::Unbounded,
        Bound::Included(value) => Bound::Included(*value),
        Bound::Excluded(value) => Bound::Excluded(*value),
    }
}

#[ensures(result == bound_value(bound))]
fn copy_bound<T: Copy>(bound: Bound<&T>) -> Bound<T> {
    match bound {
        Bound::Unbounded => Bound::Unbounded,
        Bound::Included(value) => Bound::Included(*value),
        Bound::Excluded(value) => Bound::Excluded(*value),
    }
}

macro_rules! integer_consumer {
    ($integer:ident, $draw:ty) => {
        /// Reads the range and selects using a raw draw for a full range
        /// or a supplied accepted index for a proper range.
        #[ensures({
            let low = ranges::$integer::lower(bound_value(range.start_bound_logic()));
            let high = ranges::$integer::upper(bound_value(range.end_bound_logic()));
            let full = low == <$integer>::MIN@ && high == <$integer>::MAX@;
            let valid = low <= high && (full || draw@ <= high - low);
            match result {
                None => !valid,
                Some(value) => valid && low <= value@ && value@ <= high
                    && value@ == if full {
                        let span = ranges::$integer::span();
                        let bits = draw@ % span;
                        if bits <= <$integer>::MAX@ { bits } else { bits - span }
                    } else {
                        low + draw@
                    },
            }
        })]
        pub fn $integer<R: RangeBoundsSpec<$integer>>(range: &R, draw: $draw) -> Option<$integer> {
            let start = copy_bound(range.start_bound());
            let end = copy_bound(range.end_bound());
            match ranges::$integer::plan(start, end) {
                RangePlan::Empty => None,
                RangePlan::Full => Some(ranges::$integer::full(draw)),
                RangePlan::Bounded { low, len } if draw < len => {
                    Some(ranges::$integer::bounded(low, draw))
                }
                RangePlan::Bounded { .. } => None,
            }
        }
    };
}

integer_consumer!(u8, u32);
integer_consumer!(u16, u32);
integer_consumer!(u32, u32);
integer_consumer!(u64, u64);
integer_consumer!(u128, u128);
integer_consumer!(usize, u64);
integer_consumer!(i8, u32);
integer_consumer!(i16, u32);
integer_consumer!(i32, u32);
integer_consumer!(i64, u64);
integer_consumer!(i128, u128);
integer_consumer!(isize, u64);

/// Reads the Unicode scalar bounds and selects the supplied accepted index.
#[ensures({
    let low = ranges::unicode::lower(bound_value(range.start_bound_logic()));
    let high = ranges::unicode::upper(bound_value(range.end_bound_logic()));
    let valid = low <= high && index@ <= high - low;
    match result {
        None => !valid,
        Some(value) => valid && ranges::unicode::rank(value) == low + index@,
    }
})]
pub fn unicode<R: RangeBoundsSpec<char>>(range: &R, index: u32) -> Option<char> {
    let start = copy_bound(range.start_bound());
    let end = copy_bound(range.end_bound());
    match ranges::unicode::plan(start, end) {
        Some((low, len)) if index < len => Some(ranges::unicode::bounded(low, index)),
        _ => None,
    }
}
