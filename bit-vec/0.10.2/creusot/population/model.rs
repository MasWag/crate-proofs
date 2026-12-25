#[cfg(creusot)]
mod population {
    use creusot_std::prelude::*;
    use creusot_std::logic::ops::NthBitLogic;

    #[logic(open)]
    #[variant(n)]
    #[requires(0 <= n)]
    #[ensures(0 <= result && result <= n)]
    pub fn prefix<T: NthBitLogic>(x: T, n: Int) -> Int {
        pearlite! {
            if n == 0 { 0 } else {
                prefix(x, n - 1) + if x.nth_bit(n - 1) { 1 } else { 0 }
            }
        }
    }

    macro_rules! counts {
        ($ty:ident, $width:literal) => {
            extern_spec! {
                impl $ty {
                    #[check(ghost)]
                    #[ensures(result@ == prefix(self, $width))]
                    fn count_ones(self) -> u32;

                    #[check(ghost)]
                    #[ensures(result@ == $width - prefix(self, $width))]
                    fn count_zeros(self) -> u32;
                }
            }
        };
    }
    counts!(u8, 8);
    counts!(u16, 16);
    counts!(u32, 32);
    counts!(u64, 64);
    counts!(usize, 64);
}
