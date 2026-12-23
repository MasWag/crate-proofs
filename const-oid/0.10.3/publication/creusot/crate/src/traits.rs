//! Trait entry points for the verified constructor and byte-view adapters.

use creusot_std::prelude::ensures;

use crate::{Error, ObjectIdentifier, Result, decoder::ValidatedBytes};

#[cfg(creusot)]
use crate::decoder::{binary_status, owned_result};

impl TryFrom<&[u8]> for ObjectIdentifier {
    type Error = Error;

    #[ensures(owned_result(bytes@, result))]
    fn try_from(bytes: &[u8]) -> Result<Self> {
        Self::from_bytes(bytes)
    }
}

impl<'a> TryFrom<&'a [u8]> for ValidatedBytes<'a> {
    type Error = Error;

    #[ensures(match result {
        Ok(value) => value.octets() == bytes@ && binary_status(bytes@) == Ok(()),
        Err(err) => binary_status(bytes@) == Err(err),
    })]
    fn try_from(bytes: &'a [u8]) -> Result<Self> {
        Self::from_bytes(bytes)
    }
}

impl<const N: usize> AsRef<[u8]> for ObjectIdentifier<N> {
    #[ensures(result@ == self.ber.bytes@.subsequence(0, self.ber.length@))]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl AsRef<[u8]> for ValidatedBytes<'_> {
    #[ensures(result@ == self.octets())]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}
