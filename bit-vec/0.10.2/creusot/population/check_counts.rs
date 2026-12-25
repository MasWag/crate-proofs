// Compare the release wrappers to a shift-and-add oracle.
use bit_vec::BitBlock;

fn main() {
    macro_rules! check {
        ($ty:ty, $value:expr) => {{
            let x = $value as $ty;
            let width = <$ty>::BITS as usize;
            let ones: usize = (0..width).map(|i| ((x >> i) & 1) as usize).sum();
            assert_eq!(<$ty as BitBlock>::count_ones(x), ones);
            assert_eq!(<$ty as BitBlock>::count_zeros(x), width - ones);
        }};
    }
    for x in 0..=u8::MAX {
        check!(u8, x);
    }
    for x in 0..=u16::MAX {
        check!(u16, x);
    }
    let mut state = 1u64;
    for x in (0..64).flat_map(|i| [1u64 << i, !(1u64 << i)]).chain(
        (0..65536).map(|_| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            state
        }),
    ) {
        check!(u32, x);
        check!(u64, x);
        check!(usize, x);
    }
}
