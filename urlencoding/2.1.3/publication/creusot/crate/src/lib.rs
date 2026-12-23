//! Verification fork of selected urlencoding 2.1.3 operations.
use creusot_std::prelude::*;

extern_spec! {
    impl str {
        #[check(ghost)]
        #[ensures(result@ == self@.to_bytes())]
        fn as_bytes(&self) -> &[u8];
    }
}

pub mod decode;
pub mod encode;
pub mod writer;
pub use decode::{decode, decode_binary};
pub use encode::{encode, encode_binary, Encoded};

// Std I/O and formatting adapters exercised by the differential tests.
#[cfg(not(creusot))]
mod native_io {
    use super::{
        writer::{encode_into, ChunkSink},
        Encoded,
    };
    use std::{fmt, io};
    use creusot_std::prelude::*;

    struct IoSink<'a, W>(&'a mut W);
    impl<W: io::Write> ChunkSink for IoSink<'_, W> {
        type Error = io::Error;
        fn write(&mut self, chunk: &str, _: Snapshot<(Int, Int)>) -> io::Result<()> {
            self.0.write_all(chunk.as_bytes())
        }
    }
    impl<S: AsRef<[u8]>> Encoded<S> {
        pub fn write<W: io::Write>(&self, w: &mut W) -> io::Result<()> {
            encode_into(self.0.as_ref(), false, &mut IoSink(w))?;
            Ok(())
        }
    }
    struct FmtSink<'a, 'b>(&'a mut fmt::Formatter<'b>);
    impl ChunkSink for FmtSink<'_, '_> {
        type Error = fmt::Error;
        fn write(&mut self, chunk: &str, _: Snapshot<(Int, Int)>) -> fmt::Result {
            self.0.write_str(chunk)
        }
    }
    impl<S: AsRef<[u8]>> fmt::Display for Encoded<S> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            encode_into(self.0.as_ref(), false, &mut FmtSink(f))?;
            Ok(())
        }
    }
}
