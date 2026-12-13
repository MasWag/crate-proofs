//! Concrete validator call for the nonminimal encoding of 1.2.0.
use crate::decoder::{ValidatedBytes, tails_status};
use creusot_std::prelude::*;

#[ensures(result)]
#[check(terminates)]
pub fn accepts_nonminimal_zero() -> bool {
    let bytes = [42u8, 128u8, 0u8];
    proof_assert!(tails_status(bytes@, 3, 0, false) == Ok(()));
    proof_assert!(tails_status(bytes@, 2, 0, true) == Ok(()));
    proof_assert!(tails_status(bytes@, 1, 0, false) == Ok(()));
    match ValidatedBytes::from_bytes(&bytes) {
        Ok(_) => true,
        Err(_) => false,
    }
}
