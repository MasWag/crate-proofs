#[cfg(creusot)]
use crate::lookup::{ascii_continue, ascii_start};
use crate::tables::{ASCII_CONTINUE, ASCII_START};
use creusot_std::prelude::*;

#[bitwise_proof]
#[check(terminates)]
#[requires(shift@ < 128)]
#[ensures(result == ascii_start(shift@))]
pub(crate) fn start(shift: u32) -> bool {
    ASCII_START & (1 << shift as u128) != 0
}

#[bitwise_proof]
#[check(terminates)]
#[requires(shift@ < 128)]
#[ensures(result == ascii_continue(shift@))]
pub(crate) fn continuation(shift: u32) -> bool {
    ASCII_CONTINUE & (1 << shift as u128) != 0
}

#[bitwise_proof]
#[check(terminates)]
#[ensures(result == (byte@ % 2 != 0))]
pub(crate) fn odd(byte: u8) -> bool {
    byte & 1 != 0
}
