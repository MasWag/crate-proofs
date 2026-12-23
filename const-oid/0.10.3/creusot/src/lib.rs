use creusot_std::prelude::{Invariant, check, ensures, logic};

#[macro_use]
mod checked;
pub mod decoder;
mod error;
mod encoder;
mod parser;
mod traits;
#[cfg(creusot)]
mod witnesses;
pub use error::{Error, Result};

pub type Arc = u32;

#[derive(Copy, Clone)]
#[cfg_attr(not(creusot), derive(Debug, Eq, PartialEq))]
struct Buffer<const N: usize> {
    bytes: [u8; N],
    length: u8,
}

#[derive(Copy, Clone)]
#[cfg_attr(not(creusot), derive(Debug, Eq, PartialEq))]
pub struct ObjectIdentifier<const N: usize = 39> {
    ber: Buffer<N>,
}

impl<const N: usize> Invariant for ObjectIdentifier<N> {
    #[logic(open(crate))]
    fn invariant(self) -> bool {
        pearlite! { self.ber.length@ <= N@ }
    }
}

impl<const N: usize> ObjectIdentifier<N> {
    #[ensures(result@ == self.ber.bytes@.subsequence(0, self.ber.length@))]
    #[check(terminates)]
    pub const fn as_bytes(&self) -> &[u8] {
        self.ber.bytes.as_slice().split_at(self.ber.length as usize).0
    }
}
