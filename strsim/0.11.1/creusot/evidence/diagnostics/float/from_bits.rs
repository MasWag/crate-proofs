use creusot_std::prelude::*;
#[ensures(result == result)]
pub fn from_bits(bits: u64) -> f64 {
    f64::from_bits(bits)
}
fn main() {}
