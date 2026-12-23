// Minimized: a byte-string literal compared with a byte slice.
#![allow(dead_code)]
#[cfg(creusot)]
#[allow(unused_imports)]
use creusot_std::prelude::*;
pub fn q(b: &[u8]) -> bool {
    b == b"+0"
}
