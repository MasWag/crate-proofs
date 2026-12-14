//! Verification adaptation of diff 0.1.13. Ghost snapshots disappear in native builds.
#![cfg_attr(not(creusot), allow(unused_variables))]

mod api;
mod dp;
mod reverse;
mod text;

pub use api::{slice, Result};
pub use text::{chars, lines};
