use std::ops::Bound;

use creusot_std::prelude::*;

/// Instructions for selecting a value after reading the range bounds.
pub enum RangePlan<T, U> {
    Empty,
    Full,
    Bounded { low: T, len: U },
}

macro_rules! integer_positions {
    (unsigned, $t:ty, $unsigned:ty) => {
        #[ensures(result@ == value@ - <$t>::MIN@)]
        fn position(value: $t) -> $unsigned {
            value
        }

        #[ensures(result@ == offset@ + <$t>::MIN@)]
        fn from_position(offset: $unsigned) -> $t {
            offset
        }

        #[ensures(result@ == if bits@ <= <$t>::MAX@ { bits@ } else { bits@ - span() })]
        fn from_bits(bits: $unsigned) -> $t {
            bits
        }
    };
    (signed, $t:ty, $unsigned:ty) => {
        #[ensures(result@ == value@ - <$t>::MIN@)]
        fn position(value: $t) -> $unsigned {
            if value < 0 {
                (value - <$t>::MIN) as $unsigned
            } else {
                value as $unsigned + (<$t>::MAX as $unsigned + 1)
            }
        }

        #[ensures(result@ == offset@ + <$t>::MIN@)]
        fn from_position(offset: $unsigned) -> $t {
            let max = <$t>::MAX as $unsigned;
            if offset <= max {
                <$t>::MIN + offset as $t
            } else {
                (offset - (max + 1)) as $t
            }
        }

        #[ensures(result@ == if bits@ <= <$t>::MAX@ { bits@ } else { bits@ - span() })]
        fn from_bits(bits: $unsigned) -> $t {
            let max = <$t>::MAX as $unsigned;
            if bits <= max {
                bits as $t
            } else {
                from_position(bits - (max + 1))
            }
        }
    };
}

macro_rules! integer_range {
    ($module:ident, $t:ty, $unsigned:ty, $draw:ty, $signedness:ident) => {
        pub mod $module {
            use super::{Bound, RangePlan};
            use creusot_std::prelude::*;

            #[logic(open, inline)]
            pub fn lower(start: Bound<$t>) -> Int {
                pearlite! {
                    match start {
                        Bound::Unbounded => <$t>::MIN@,
                        Bound::Included(value) => value@,
                        Bound::Excluded(value) => value@ + 1,
                    }
                }
            }

            #[logic(open, inline)]
            pub fn upper(end: Bound<$t>) -> Int {
                pearlite! {
                    match end {
                        Bound::Unbounded => <$t>::MAX@,
                        Bound::Included(value) => value@,
                        Bound::Excluded(value) => value@ - 1,
                    }
                }
            }

            #[logic(open, inline)]
            pub fn span() -> Int {
                pearlite! { <$t>::MAX@ - <$t>::MIN@ + 1 }
            }

            integer_positions!($signedness, $t, $unsigned);

            #[ensures(match result {
                        RangePlan::Empty => lower(start) > upper(end),
                        RangePlan::Full => lower(start) == <$t>::MIN@ && upper(end) == <$t>::MAX@,
                        RangePlan::Bounded { low, len } => low@ == lower(start)
                            && len@ == upper(end) - lower(start) + 1
                            && 0 < len@ && len@ < span(),
                    })]
            pub fn plan(start: Bound<$t>, end: Bound<$t>) -> RangePlan<$t, $draw> {
                let low = match start {
                    Bound::Unbounded => <$t>::MIN,
                    Bound::Included(value) => value,
                    Bound::Excluded(value) => {
                        if value == <$t>::MAX {
                            return RangePlan::Empty;
                        }
                        value + 1
                    }
                };
                let high = match end {
                    Bound::Unbounded => <$t>::MAX,
                    Bound::Included(value) => value,
                    Bound::Excluded(value) => {
                        if value == <$t>::MIN {
                            return RangePlan::Empty;
                        }
                        value - 1
                    }
                };
                if low > high {
                    return RangePlan::Empty;
                }
                if low == <$t>::MIN && high == <$t>::MAX {
                    return RangePlan::Full;
                }
                let len = position(high) - position(low) + 1;
                RangePlan::Bounded { low, len: len as $draw }
            }

            #[ensures({
                        let bits = draw@ % span();
                        result@ == if bits <= <$t>::MAX@ { bits } else { bits - span() }
                    })]
            pub fn full(draw: $draw) -> $t {
                let max = <$unsigned>::MAX as $draw;
                let bits = if max == <$draw>::MAX { draw } else { draw % (max + 1) };
                from_bits(bits as $unsigned)
            }

            #[requires(low@ + index@ <= <$t>::MAX@)]
            #[ensures(result@ == low@ + index@)]
            pub fn bounded(low: $t, index: $draw) -> $t {
                from_position(position(low) + index as $unsigned)
            }
        }
    };
}

integer_range!(u8, u8, u8, u32, unsigned);
integer_range!(u16, u16, u16, u32, unsigned);
integer_range!(u32, u32, u32, u32, unsigned);
integer_range!(u64, u64, u64, u64, unsigned);
integer_range!(u128, u128, u128, u128, unsigned);
integer_range!(usize, usize, usize, u64, unsigned);
integer_range!(i8, i8, u8, u32, signed);
integer_range!(i16, i16, u16, u32, signed);
integer_range!(i32, i32, u32, u32, signed);
integer_range!(i64, i64, u64, u64, signed);
integer_range!(i128, i128, u128, u128, signed);
integer_range!(isize, isize, usize, u64, signed);

/// Interprets the low bit of a raw stream word as the release's boolean.
#[ensures(result == (word@ % 2 == 0))]
pub fn boolean(word: u64) -> bool {
    word % 2 == 0
}

/// Validates the divisor before any bounded digit draw.
#[ensures(match result {
    None => base@ == 0 || 36 < base@,
    Some(len) => len == base && 1 <= len@ && len@ <= 36,
})]
pub fn digit_len(base: u32) -> Option<u32> {
    if base == 0 || base > 36 {
        None
    } else {
        Some(base)
    }
}

#[requires(index@ < 36)]
#[ensures(result@ == if index@ < 10 { 48 + index@ } else { 97 + index@ - 10 })]
pub fn digit(index: u32) -> char {
    let index = index as u8;
    if index < 10 {
        (b'0' + index) as char
    } else {
        (b'a' + index - 10) as char
    }
}

#[requires(index@ < 26)]
#[ensures(result@ == 65 + index@)]
pub fn uppercase(index: usize) -> char {
    (b'A' + index as u8) as char
}

#[requires(index@ < 26)]
#[ensures(result@ == 97 + index@)]
pub fn lowercase(index: usize) -> char {
    (b'a' + index as u8) as char
}

#[requires(index@ < 52)]
#[ensures(result@ == if index@ < 26 { 65 + index@ } else { 97 + index@ - 26 })]
pub fn alphabetic(index: usize) -> char {
    if index < 26 {
        uppercase(index)
    } else {
        lowercase(index - 26)
    }
}

#[requires(index@ < 62)]
#[ensures(result@ == if index@ < 26 { 65 + index@ } else if index@ < 52 { 97 + index@ - 26 } else { 48 + index@ - 52 })]
pub fn alphanumeric(index: usize) -> char {
    if index < 52 {
        alphabetic(index)
    } else {
        digit((index - 52) as u32)
    }
}

pub mod unicode {
    use super::Bound;
    use creusot_std::prelude::*;

    const SURROGATE_START: u32 = 0xd800;
    const SURROGATE_LEN: u32 = 0x800;
    pub const LAST_RANK: u32 = 0x10f7ff;

    #[logic(open, inline)]
    pub fn rank(scalar: char) -> Int {
        pearlite! { if scalar@ < 0xd800 { scalar@ } else { scalar@ - 0x800 } }
    }

    #[logic(open, inline)]
    pub fn lower(start: Bound<char>) -> Int {
        pearlite! {
            match start {
                Bound::Unbounded => 0,
                Bound::Included(value) => rank(value),
                Bound::Excluded(value) => rank(value) + 1,
            }
        }
    }

    #[logic(open, inline)]
    pub fn upper(end: Bound<char>) -> Int {
        pearlite! {
            match end {
                Bound::Unbounded => LAST_RANK@,
                Bound::Included(value) => rank(value),
                Bound::Excluded(value) => rank(value) - 1,
            }
        }
    }

    #[ensures(result@ == rank(scalar) && result@ <= LAST_RANK@)]
    fn to_rank(scalar: char) -> u32 {
        let code = u32::from(scalar);
        if code < SURROGATE_START {
            code
        } else {
            code - SURROGATE_LEN
        }
    }

    #[ensures(match result {
        None => lower(start) > upper(end),
        Some((low, len)) => low@ == lower(start) && 0 < len@
            && low@ + len@ - 1 == upper(end) && upper(end) <= LAST_RANK@,
    })]
    pub fn plan(start: Bound<char>, end: Bound<char>) -> Option<(u32, u32)> {
        let low = match start {
            Bound::Unbounded => 0,
            Bound::Included(value) => to_rank(value),
            Bound::Excluded(value) => to_rank(value) + 1,
        };
        let high = match end {
            Bound::Unbounded => LAST_RANK,
            Bound::Included(value) => to_rank(value),
            Bound::Excluded(value) => {
                let value = to_rank(value);
                if value == 0 {
                    return None;
                }
                value - 1
            }
        };
        if low > high {
            None
        } else {
            Some((low, high - low + 1))
        }
    }

    #[cfg(creusot)]
    extern_spec! {
        impl From<char> for u32 {
            #[ensures(result@ == scalar@)]
            fn from(scalar: char) -> u32;
        }

        mod core {
            mod char {
                #[ensures(match result {
                    Some(scalar) => scalar@ == value@,
                    None => value@ > 0x10ffff || (0xd800 <= value@ && value@ < 0xe000),
                })]
                fn from_u32(value: u32) -> Option<char>;
            }
        }
    }

    #[requires(low@ + index@ <= LAST_RANK@)]
    #[ensures(rank(result) == low@ + index@)]
    pub fn bounded(low: u32, index: u32) -> char {
        let rank = low + index;
        let code = if rank < SURROGATE_START {
            rank
        } else {
            rank + SURROGATE_LEN
        };
        core::char::from_u32(code).unwrap()
    }
}
