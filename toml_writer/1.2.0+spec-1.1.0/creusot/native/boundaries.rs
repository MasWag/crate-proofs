use creusot_std::prelude::*;

#[ensures(result@ == s@.to_bytes())]
pub fn bytes(s: &str) -> &[u8] { s.as_bytes() }

#[ensures(result@.len() > 0)]
pub fn digits(i: i32) -> String { format!("{i}") }

#[ensures(!result || v != v)]
pub fn nan(v: f64) -> bool { v.is_nan() }
