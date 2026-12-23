use creusot_std::prelude::*;
const ONE: f64 = 1.0;
const THREE: f64 = 3.0;

#[logic]
#[builtin("creusot.float.Float64.sub")]
fn sub(_a: f64, _b: f64) -> f64 { dead }

#[logic]
#[builtin("creusot.float.Float64.div")]
fn div(_a: f64, _b: f64) -> f64 { dead }

#[ensures(result == sub(ONE, div(d, n)))]
pub fn normalization(d: f64, n: f64) -> f64 {
    1.0f64 - d / n
}

#[ensures(result == sub(ONE, div(ONE, THREE)))]
pub fn normalization_constants() -> f64 {
    1.0f64 - 1.0f64 / 3.0f64
}
fn main() {}
