use creusot_std::prelude::*;
#[ensures(result@ == 4607182418800017408)]
pub fn bits() -> u64 {
    1.0f64.to_bits()
}
fn main() {}
