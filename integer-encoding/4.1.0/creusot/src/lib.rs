// Only the release VarInt module participates in this proof workspace.
#![forbid(unsafe_code)]
#[cfg(creusot)]
mod spec;
mod varint;
pub use varint::VarInt;
