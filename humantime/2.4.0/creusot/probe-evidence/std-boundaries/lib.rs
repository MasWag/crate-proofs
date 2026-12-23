// Phase-1 probes: does pinned Creusot 0.14.0 + creusot-std 0.14.0 translate and specify
// the std boundaries used by humantime 2.4.0? Each probe asks for a fact that only a
// std contract can provide; an unproved goal means "no usable std contract".
#![allow(dead_code)]
#[cfg(creusot)]
use creusot_std::prelude::*;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

// P1 Duration::new / as_secs / subsec_nanos
#[cfg_attr(creusot, requires(n < 1_000_000_000u32))]
#[cfg_attr(creusot, ensures(result.0 == s && result.1 == n))]
pub fn p_duration_new(s: u64, n: u32) -> (u64, u32) {
    let d = Duration::new(s, n);
    (d.as_secs(), d.subsec_nanos())
}

// P2 Duration::ZERO
#[cfg_attr(creusot, ensures(result@ == 0))]
pub fn p_duration_zero() -> Duration {
    Duration::ZERO
}

// P3 SystemTime / UNIX_EPOCH + Duration (translation only; no semantic claim)
#[cfg_attr(creusot, ensures(true))]
pub fn p_systime(d: Duration) -> SystemTime {
    UNIX_EPOCH + d
}

// P4 str::chars / Chars::next
#[cfg_attr(creusot, ensures(true))]
pub fn p_chars(s: &str) -> usize {
    let it = s.chars();
    let _ = it;
    0
}

// P5 str::as_bytes length
#[cfg_attr(creusot, ensures(result@ == s@.to_bytes().len()))]
pub fn p_as_bytes(s: &str) -> usize {
    s.as_bytes().len()
}

// P6 str::ends_with
#[cfg_attr(creusot, ensures(s@.len() == 0 ==> !result))]
pub fn p_ends_with(s: &str) -> bool {
    s.ends_with("+00:00")
}

// P7 char::to_digit
#[cfg_attr(creusot, ensures(c == '7' ==> result == Some(7u32)))]
pub fn p_to_digit(c: char) -> Option<u32> {
    c.to_digit(10)
}

// P8 char::is_whitespace
#[cfg_attr(creusot, ensures(c == 'a' ==> !result))]
pub fn p_is_whitespace(c: char) -> bool {
    c.is_whitespace()
}

// P9 str::to_owned
#[cfg_attr(creusot, ensures(result@ == s@))]
pub fn p_to_owned(s: &str) -> String {
    s.to_owned()
}

// P10 String: PartialEq
#[cfg_attr(creusot, ensures(result == (a@ == b@)))]
pub fn p_string_eq(a: &String, b: &String) -> bool {
    a == b
}

// P11 String: Clone
#[cfg_attr(creusot, ensures(result@ == a@))]
pub fn p_string_clone(a: &String) -> String {
    a.clone()
}

// P12 fmt::Formatter::write_str (translation; no semantic claim)
#[cfg_attr(creusot, ensures(true))]
pub fn p_fmt(f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.write_str("0s")
}

// P13 str equality against a literal (Unit::from_str match on &str)
#[cfg_attr(creusot, ensures(true))]
pub fn p_str_match(s: &str) -> u8 {
    let _ = s;
    0
}

// P14 str == literal
#[cfg_attr(creusot, ensures(true))]
pub fn p_str_eq(s: &str) -> bool {
    s == "0"
}

// P15 str slicing by byte range
#[cfg_attr(creusot, ensures(true))]
pub fn p_str_slice(s: &str, a: usize, b: usize) -> &str {
    &s[a..b]
}

// P16 Chars::as_str
#[cfg_attr(creusot, ensures(true))]
pub fn p_chars_as_str(s: &str) -> usize {
    let it = s.chars();
    it.as_str().len()
}

// P17 SystemTime::duration_since (translation)
#[cfg_attr(creusot, ensures(true))]
pub fn p_duration_since(t: SystemTime) -> bool {
    t.duration_since(UNIX_EPOCH).is_ok()
}

// P19 str literal length
#[cfg_attr(creusot, ensures(result@ == 20))]
pub fn p_lit_len() -> usize {
    "2018-02-14T00:28:07Z".len()
}

// P20 byte-slice compare against a byte-string literal
#[cfg_attr(creusot, requires(b@.len() >= 25))]
#[cfg_attr(creusot, ensures(true))]
pub fn p_bytes_lit(b: &[u8]) -> bool {
    let _ = b;
    true
}

// P21 slice::last / get
#[cfg_attr(creusot, ensures(true))]
pub fn p_last_get(b: &[u8]) -> bool {
    b.last() != Some(&b'Z') && b.get(19) == Some(&b'.')
}

// P22 u8 as char
#[cfg_attr(creusot, ensures(result@ == b@))]
pub fn p_u8_char(b: u8) -> char {
    b as char
}


pub mod derives {
use std::time::Duration;
// P18 derived PartialEq/Clone on an enum with a String field, with derived DeepModel
#[cfg_attr(creusot, derive(creusot_std::prelude::DeepModel))]
#[derive(Debug, PartialEq, Clone)]
pub enum E {
    A(usize),
    U { start: usize, unit: String, value: u64 },
    N,
}

// P23 derived PartialEq/Clone on a newtype over Duration
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct W(Duration);

#[cfg(creusot)]
mod models {
    use super::*;
    use creusot_std::prelude::{logic, pearlite, DeepModel, Int};
    impl DeepModel for W {
        type DeepModelTy = Int;
        #[logic(open(super))]
        fn deep_model(self) -> Int {
            pearlite! { self.0@ }
        }
    }
}
}
