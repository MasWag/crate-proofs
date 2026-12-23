use creusot_std::prelude::*;

#[ensures(result == result)]
pub fn cast(value: usize) -> f64 {
    value as f64
}
fn main() {}
