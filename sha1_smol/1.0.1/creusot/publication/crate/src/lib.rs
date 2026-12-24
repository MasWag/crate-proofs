//! A minimal implementation of SHA1 for rust.
//!
//! This implementation supports no_std which is the default mode.  The
//! following features are available and can be optionally enabled:
//!
//! * ``serde``: when enabled the `Digest` type can be serialized.
//! * ``std``: when enabled errors from this library implement `std::error::Error`
//!   and the `hexdigest` shortcut becomes available.
//!
//! ## Example
//!
//! ```rust
//! let mut m = sha1_smol::Sha1::new();
//! m.update(b"Hello World!");
//! assert_eq!(m.digest().to_string(),
//!            "2ef7bde608ce5404e97d5f042f95f89f1c232871");
//! ```
//!
//! The sha1 object can be updated multiple times.  If you only need to use
//! it once you can also use shortcuts (requires std):
//!
//! ```
//! # trait X { fn hexdigest(&self) -> &'static str { "2ef7bde608ce5404e97d5f042f95f89f1c232871" }}
//! # impl X for sha1_smol::Sha1 {}
//! # fn main() {
//! assert_eq!(sha1_smol::Sha1::from("Hello World!").hexdigest(),
//!            "2ef7bde608ce5404e97d5f042f95f89f1c232871");
//! # }
//! ```

#![no_std]
#![deny(missing_docs)]
#![allow(deprecated)]
#![allow(clippy::double_parens)]
#![allow(clippy::identity_op)]

extern crate creusot_std;
#[allow(unused_imports)]
use creusot_std::{
    invariant::Invariant,
    logic::{ops::IndexLogic as _, Int, Seq},
    macros::*,
    model::View,
    resolve::Resolve,
    std::ops::{FnMutExt, FnOnceExt},
    snapshot::Snapshot,
    std::iter::IteratorSpec,
};
#[cfg(creusot)]
mod models;
#[cfg(creusot)]
mod spec;
#[cfg(creusot)]
use crate::spec::*;
#[cfg(creusot)]
use creusot_std::resolve::resolve;

use core::cmp;
use core::fmt;
use core::hash;
use core::str;

mod simd;
use crate::simd::*;

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "std")]
extern crate std;

/// The length of a SHA1 digest in bytes
pub const DIGEST_LENGTH: usize = 20;

/// Represents a Sha1 hash object in memory.
#[derive(Clone)]
#[cfg_attr(not(creusot), derive(PartialOrd, Ord, PartialEq, Eq, Hash))]
pub struct Sha1 {
    state: Sha1State,
    blocks: Blocks,
    len: u64,
}

struct Blocks {
    len: u32,
    block: [u8; 64],
}

#[derive(Copy, Clone, Default)]
#[cfg_attr(not(creusot), derive(PartialOrd, Ord, PartialEq, Eq, Hash))]
struct Sha1State {
    state: [u32; 5],
}

/// Digest generated from a `Sha1` instance.
///
/// A digest can be formatted to view the digest as a hex string, or the bytes
/// can be extracted for later processing.
///
/// To retrieve a hex string result call `to_string` on it (requires that std
/// is available).
///
/// If the `serde` feature is enabled a digest can also be serialized and
/// deserialized.  Likewise a digest can be parsed from a hex string.
#[derive(Clone, Copy, Default)]
#[cfg_attr(not(creusot), derive(PartialOrd, Ord, PartialEq, Eq, Hash))]
pub struct Digest {
    data: Sha1State,
}

const DEFAULT_STATE: Sha1State = Sha1State {
    state: [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0],
};

#[inline(always)]
#[requires(input@.len() == 64)]
#[ensures(result@ == input@)]
fn as_block(input: &[u8]) -> &[u8; 64] {
    // A1: the release's raw-pointer cast is replaced by the checked conversion.
    assert!(input.len() == 64);
    let arr: &[u8; 64] = <&[u8; 64] as core::convert::TryFrom<&[u8]>>::try_from(input).unwrap();
    arr
}

impl Default for Sha1 {
    fn default() -> Sha1 {
        Sha1::new()
    }
}

impl Sha1 {
    /// Creates an fresh sha1 hash object.
    ///
    /// This is equivalent to creating a hash with `Default::default`.
    #[ensures(rep(result, Seq::empty()))]
    pub fn new() -> Sha1 {
        Sha1 {
            state: DEFAULT_STATE,
            len: 0,
            blocks: Blocks {
                len: 0,
                block: [0; 64],
            },
        }
    }

    /// Shortcut to create a sha1 from some bytes.
    ///
    /// This also lets you create a hash from a utf-8 string.  This is equivalent
    /// to making a new Sha1 object and calling `update` on it once.
    #[cfg(not(creusot))]
    pub fn from<D: AsRef<[u8]>>(data: D) -> Sha1 {
        let mut rv = Sha1::new();
        rv.update(data.as_ref());
        rv
    }

    /// Resets the hash object to it's initial state.
    #[ensures(rep(^self, Seq::empty()))]
    pub fn reset(&mut self) {
        self.state = DEFAULT_STATE;
        self.len = 0;
        self.blocks.len = 0;
    }

    /// Update hash with input data.
    #[cfg(not(creusot))]
    pub fn update(&mut self, data: &[u8]) {
        let len = &mut self.len;
        let state = &mut self.state;
        self.blocks.input(data, |block| {
            *len += block.len() as u64;
            state.process(block);
        })
    }

    /// Retrieve digest result.
    #[requires(reachable(*self))]
    #[requires(8 * (self.len@ + self.blocks.len@) < 18446744073709551616)]
    #[ensures(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len()
        ==> result.data.state@ == hash_blocks(h0(), blocks_of(pad(m, nbits))))]
    pub fn digest(&self) -> Digest {
        let mut state = self.state;
        let bits = (self.len + (self.blocks.len as u64)) * 8;
        let extra = [
            (bits >> 56) as u8,
            (bits >> 48) as u8,
            (bits >> 40) as u8,
            (bits >> 32) as u8,
            (bits >> 24) as u8,
            (bits >> 16) as u8,
            (bits >> 8) as u8,
            (bits >> 0) as u8,
        ];
        let mut last = [0; 128];
        let blocklen = self.blocks.len as usize;
        // A3: `clone_from_slice` -> `copy_from_slice` (u8 is Copy), three sites.
        last[..blocklen].copy_from_slice(&self.blocks.block[..blocklen]);
        proof_assert!(forall<i: Int> 0 <= i && i < blocklen@ ==>
            last@.subsequence(0, blocklen@)[i] == self.blocks.block@.subsequence(0, blocklen@)[i]
            && last@[i] == self.blocks.block@[i]);
        proof_assert!(forall<i: Int> blocklen@ <= i && i < 128 ==> last@[i] == 0u8);
        last[blocklen] = 0x80;
        proof_assert!(extra@ == be64(bits));
        proof_assert!(blocklen@ == self.blocks.len@);
        proof_assert!(forall<i: Int> 0 <= i && i < 128 ==> last@[i] == if i < blocklen@ {
            self.blocks.block@[i] } else if i == blocklen@ { 0x80u8 } else { 0u8 });
        proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==> {
            lemma_pad_zeros(self.len@ / 64, blocklen@);
            self.len@ == 64 * (self.len@ / 64) && m.len() == 64 * (self.len@ / 64) + blocklen@
        });
        let buf = snapshot!(self.blocks.block@.subsequence(0, self.blocks.len@));
        proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==>
            nbits == bits && m.subsequence(self.len@, m.len()) == *buf);
        proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==> {
            lemma_split_at(m, self.len@);
            lemma_pad_split(m, m.subsequence(0, self.len@), *buf, nbits);
            pad(m, nbits) == m.subsequence(0, self.len@).concat(
                buf.push_back(0x80u8).concat(zeros(pad_zeros(m.len()))).concat(be64(nbits)))
        });

        if blocklen < 56 {
            last[56..64].copy_from_slice(&extra);
            proof_assert!(forall<i: Int> 0 <= i && i < 8 ==>
                last@.subsequence(56, 64)[i] == extra@[i] && last@[56 + i] == extra@[i]);
            proof_assert!(forall<i: Int> 0 <= i && i < 64 ==> last@[i] == if i < blocklen@ {
                self.blocks.block@[i] } else if i == blocklen@ { 0x80u8 } else if i < 56 { 0u8 }
                else { be64(bits)[i - 56] });
            let t1 = snapshot!(buf.push_back(0x80u8).concat(zeros(55 - blocklen@)).concat(be64(bits)));
            proof_assert!(t1.len() == 64);
            proof_assert!(forall<i: Int> 0 <= i && i < 64 ==> t1[i] == if i < blocklen@ {
                self.blocks.block@[i] } else if i == blocklen@ { 0x80u8 } else if i < 56 { 0u8 }
                else { be64(bits)[i - 56] });
            proof_assert!(forall<i: Int> 0 <= i && i < 64 ==> last@.subsequence(0, 64)[i] == last@[i]);
            proof_assert!(last@.subsequence(0, 64).ext_eq(*t1));
            state.process(as_block(&last[0..64]));
            proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==>
                pad_zeros(m.len()) == 55 - blocklen@);
            proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==>
                pad(m, nbits) == m.subsequence(0, self.len@).concat(last@.subsequence(0, 64)));
            proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==> {
                lemma_final_one(h0(), m.subsequence(0, self.len@), last@.subsequence(0, 64), pad(m, nbits));
                state.state@ == hash_blocks(h0(), blocks_of(pad(m, nbits)))
            });
        } else {
            last[120..128].copy_from_slice(&extra);
            proof_assert!(forall<i: Int> 0 <= i && i < 8 ==>
                last@.subsequence(120, 128)[i] == extra@[i] && last@[120 + i] == extra@[i]);
            proof_assert!(forall<i: Int> 0 <= i && i < 128 ==> last@[i] == if i < blocklen@ {
                self.blocks.block@[i] } else if i == blocklen@ { 0x80u8 } else if i < 120 { 0u8 }
                else { be64(bits)[i - 120] });
            proof_assert!(last@.ext_eq(
                buf.push_back(0x80u8).concat(zeros(119 - blocklen@)).concat(be64(bits))));
            proof_assert!(last@.ext_eq(last@.subsequence(0, 64).concat(last@.subsequence(64, 128))));
            state.process(as_block(&last[0..64]));
            proof_assert!(state.state@ == compress_code(self.state.state@, last@.subsequence(0, 64)));
            state.process(as_block(&last[64..128]));
            proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==>
                pad_zeros(m.len()) == 119 - blocklen@);
            proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==>
                pad(m, nbits) == m.subsequence(0, self.len@).concat(last@));
            proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==> {
                Seq::concat_assoc(m.subsequence(0, self.len@), last@.subsequence(0, 64),
                    last@.subsequence(64, 128));
                pad(m, nbits) == m.subsequence(0, self.len@).concat(last@.subsequence(0, 64))
                    .concat(last@.subsequence(64, 128))
            });
            proof_assert!(forall<m: Seq<u8>, nbits: u64> rep(*self, m) && nbits@ == 8 * m.len() ==> {
                lemma_final_two(h0(), m.subsequence(0, self.len@), last@.subsequence(0, 64),
                    last@.subsequence(64, 128), pad(m, nbits));
                state.state@ == hash_blocks(h0(), blocks_of(pad(m, nbits)))
            });
        }

        Digest { data: state }
    }

    /// Retrieve the digest result as hex string directly.
    ///
    /// (The function is only available if the `alloc` feature is enabled)
    #[cfg(feature = "alloc")]
    pub fn hexdigest(&self) -> std::string::String {
        use std::string::ToString;
        self.digest().to_string()
    }
}

impl Digest {
    /// Returns the 160 bit (20 byte) digest as a byte array.
    #[ensures(result@.ext_eq(digest_bytes(self.data.state@)))]
    pub fn bytes(&self) -> [u8; DIGEST_LENGTH] {
        [
            (self.data.state[0] >> 24) as u8,
            (self.data.state[0] >> 16) as u8,
            (self.data.state[0] >> 8) as u8,
            (self.data.state[0] >> 0) as u8,
            (self.data.state[1] >> 24) as u8,
            (self.data.state[1] >> 16) as u8,
            (self.data.state[1] >> 8) as u8,
            (self.data.state[1] >> 0) as u8,
            (self.data.state[2] >> 24) as u8,
            (self.data.state[2] >> 16) as u8,
            (self.data.state[2] >> 8) as u8,
            (self.data.state[2] >> 0) as u8,
            (self.data.state[3] >> 24) as u8,
            (self.data.state[3] >> 16) as u8,
            (self.data.state[3] >> 8) as u8,
            (self.data.state[3] >> 0) as u8,
            (self.data.state[4] >> 24) as u8,
            (self.data.state[4] >> 16) as u8,
            (self.data.state[4] >> 8) as u8,
            (self.data.state[4] >> 0) as u8,
        ]
    }
}

impl Blocks {
    #[requires(self.len@ < 64)]
    #[requires(forall<j: Int, g: F, b: &[u8; 64]>
        #[trigger(chain(f, blocks_of(self.block@.subsequence(0, self.len@).concat(input@)).subsequence(0, j), g), g.precondition((b,)))]
        0 <= j && j < blocks_of(self.block@.subsequence(0, self.len@).concat(input@)).len()
        && chain(f, blocks_of(self.block@.subsequence(0, self.len@).concat(input@)).subsequence(0, j), g)
        && b@ == blocks_of(self.block@.subsequence(0, self.len@).concat(input@))[j]
        ==> g.precondition((b,)))]
    #[ensures(exists<g: F>
        chain(f, blocks_of(self.block@.subsequence(0, self.len@).concat(input@)), g) && resolve(g))]
    #[ensures((^self).len@ == (self.block@.subsequence(0, self.len@).concat(input@)).len() % 64)]
    #[ensures((^self).block@.subsequence(0, (^self).len@).ext_eq(
        (self.block@.subsequence(0, self.len@).concat(input@)).subsequence(
            64 * blocks_of(self.block@.subsequence(0, self.len@).concat(input@)).len(),
            (self.block@.subsequence(0, self.len@).concat(input@)).len())))]
    fn input<F>(&mut self, mut input: &[u8], mut f: F)
    where
        F: FnMut(&[u8; 64]),
    {
        let p = snapshot!(self.block@.subsequence(0, self.len@).concat(input@));
        let bs = snapshot!(blocks_of(*p));
        let f0 = snapshot!(f);
        let mut k = snapshot!(0);
        let old_block = snapshot!(self.block@);
        if self.len > 0 {
            let len = self.len as usize;
            let amt = cmp::min(input.len(), self.block.len() - len);
            // A3: `clone_from_slice` -> `copy_from_slice` (u8 is Copy).
            self.block[len..len + amt].copy_from_slice(&input[..amt]);
            proof_assert!(forall<i: Int> 0 <= i && i < len@ ==>
                self.block@[i] == old_block[i] && p[i] == old_block.subsequence(0, len@)[i]);
            proof_assert!(forall<i: Int> len@ <= i && i < len@ + amt@ ==>
                self.block@.subsequence(len@, len@ + amt@)[i - len@] == input@.subsequence(0, amt@)[i - len@]
                && self.block@[i] == input@[i - len@] && p[i] == input@[i - len@]);
            proof_assert!(forall<i: Int> 0 <= i && i < len@ + amt@ ==> self.block@[i] == p[i]);
            if len + amt == self.block.len() {
                proof_assert!(self.block@.ext_eq(p.subsequence(0, 64)));
                proof_assert!(bs[0].ext_eq(p.subsequence(0, 64)));
                proof_assert!(bs.subsequence(0, 0).ext_eq(Seq::empty()));
                proof_assert!(chain(*f0, bs.subsequence(0, 0), f));
                proof_assert!(0 < bs.len() && (&self.block)@ == bs[0]);
                let f_before = snapshot!(f);
                f(&self.block);
                proof_assert!(bs.subsequence(0, 1).subsequence(0, 0).ext_eq(Seq::empty()));
                proof_assert!(f_before.postcondition_mut((&self.block,), f, ()));
                proof_assert!(chain(*f0, bs.subsequence(0, 1), f));
                k = snapshot!(1);
                self.len = 0;
                input = &input[amt..];
                proof_assert!(input@.ext_eq(p.subsequence(64, p.len())));
            } else {
                self.len += amt as u32;
                proof_assert!(self.block@.subsequence(0, self.len@).ext_eq(p.subsequence(0, p.len())));
                proof_assert!(bs.len() == 0);
                return;
            }
        }
        assert_eq!(self.len, 0);
        // A2: `for chunk in input.chunks(64)` as the same `Chunks::next` steps.
        let mut chunks_rest: &[u8] = input;
        #[invariant(0 <= *k && 64 * *k + self.len@ + chunks_rest@.len() == p.len())]
        #[invariant(chunks_rest@.ext_eq(p.subsequence(p.len() - chunks_rest@.len(), p.len())))]
        #[invariant(self.len@ < 64 && (self.len@ == 0 || chunks_rest@.len() == 0))]
        #[invariant(self.block@.subsequence(0, self.len@).ext_eq(p.subsequence(64 * *k, 64 * *k + self.len@)))]
        #[invariant(chain(*f0, bs.subsequence(0, *k), f))]
        while !chunks_rest.is_empty() {
            let chunk_size = cmp::min(chunks_rest.len(), 64);
            let old_rest = snapshot!(chunks_rest);
            let (chunk, chunks_tail) = chunks_rest.split_at(chunk_size);
            chunks_rest = chunks_tail;
            proof_assert!(forall<i: Int> 0 <= i && i < chunks_rest@.len() ==>
                chunks_rest@[i] == old_rest@[chunk_size@ + i]
                && old_rest@[chunk_size@ + i] == p[p.len() - old_rest@.len() + chunk_size@ + i]);
            proof_assert!(forall<i: Int> 0 <= i && i < chunk@.len() ==>
                chunk@[i] == old_rest@[i] && old_rest@[i] == p[p.len() - old_rest@.len() + i]);
            if chunk.len() == 64 {
                proof_assert!(bs[*k].ext_eq(chunk@));
                let f_before = snapshot!(f);
                let blk = as_block(chunk);
                proof_assert!(*k < bs.len() && blk@ == bs[*k] && chain(*f0, bs.subsequence(0, *k), f));
                f(blk);
                proof_assert!(bs.subsequence(0, *k + 1).subsequence(0, *k).ext_eq(bs.subsequence(0, *k)));
                proof_assert!(f_before.postcondition_mut((blk,), f, ()));
                proof_assert!(chain(*f0, bs.subsequence(0, *k + 1), f));
                k = snapshot!(*k + 1);
            } else {
                // A3: `clone_from_slice` -> `copy_from_slice` (u8 is Copy).
                self.block[..chunk.len()].copy_from_slice(chunk);
                self.len = chunk.len() as u32;
            }
        }
        proof_assert!(*k == bs.len());
        proof_assert!(bs.subsequence(0, *k).ext_eq(*bs));
    }
}

// Round key constants
const K0: u32 = 0x5A827999u32;
const K1: u32 = 0x6ED9EBA1u32;
const K2: u32 = 0x8F1BBCDCu32;
const K3: u32 = 0xCA62C1D6u32;

/// Not an intrinsic, but gets the first element of a vector.
#[inline]
#[ensures(result == first(w0))]
fn sha1_first(w0: u32x4) -> u32 {
    w0.0
}

/// Not an intrinsic, but adds a word to the first element of a vector.
#[inline]
#[ensures(result == first_add(e, w0))]
fn sha1_first_add(e: u32, w0: u32x4) -> u32x4 {
    let u32x4(a, b, c, d) = w0;
    u32x4(e.wrapping_add(a), b, c, d)
}

/// Emulates `llvm.x86.sha1msg1` intrinsic.
#[ensures(result == msg1(a, b))]
fn sha1msg1(a: u32x4, b: u32x4) -> u32x4 {
    let u32x4(_, _, w2, w3) = a;
    let u32x4(w4, w5, _, _) = b;
    a ^ u32x4(w2, w3, w4, w5)
}

/// Emulates `llvm.x86.sha1msg2` intrinsic.
#[ensures(same4(result, msg2(a, b)))]
fn sha1msg2(a: u32x4, b: u32x4) -> u32x4 {
    let u32x4(x0, x1, x2, x3) = a;
    let u32x4(_, w13, w14, w15) = b;

    let w16 = (x0 ^ w13).rotate_left(1);
    let w17 = (x1 ^ w14).rotate_left(1);
    let w18 = (x2 ^ w15).rotate_left(1);
    let w19 = (x3 ^ w16).rotate_left(1);

    u32x4(w16, w17, w18, w19)
}

/// Emulates `llvm.x86.sha1nexte` intrinsic.
#[inline]
#[ensures(result == first_half(abcd, msg))]
fn sha1_first_half(abcd: u32x4, msg: u32x4) -> u32x4 {
    sha1_first_add(sha1_first(abcd).rotate_left(30), msg)
}

/// Emulates `llvm.x86.sha1rnds4` intrinsic.
/// Performs 4 rounds of the message block digest.
#[requires(0 <= i@ && i@ <= 3)]
#[ensures(same4(result, round_x4(abcd, work, i@)))]
fn sha1_digest_round_x4(abcd: u32x4, work: u32x4, i: i8) -> u32x4 {
    const K0V: u32x4 = u32x4(K0, K0, K0, K0);
    const K1V: u32x4 = u32x4(K1, K1, K1, K1);
    const K2V: u32x4 = u32x4(K2, K2, K2, K2);
    const K3V: u32x4 = u32x4(K3, K3, K3, K3);

    match i {
        0 => sha1rnds4c(abcd, work + K0V),
        1 => sha1rnds4p(abcd, work + K1V),
        2 => sha1rnds4m(abcd, work + K2V),
        3 => sha1rnds4p(abcd, work + K3V),
        _ => panic!("unknown icosaround index"),
    }
}

/// Not an intrinsic, but helps emulate `llvm.x86.sha1rnds4` intrinsic.
#[ensures(result == rnds4c(abcd, msg))]
fn sha1rnds4c(abcd: u32x4, msg: u32x4) -> u32x4 {
    let u32x4(mut a, mut b, mut c, mut d) = abcd;
    let u32x4(t, u, v, w) = msg;
    let mut e = 0u32;

    macro_rules! bool3ary_202 {
        ($a:expr, $b:expr, $c:expr) => {
            ($c ^ ($a & ($b ^ $c)))
        };
    } // Choose, MD5F, SHA1C

    e = e
        .wrapping_add(a.rotate_left(5))
        .wrapping_add(bool3ary_202!(b, c, d))
        .wrapping_add(t);
    b = b.rotate_left(30);

    d = d
        .wrapping_add(e.rotate_left(5))
        .wrapping_add(bool3ary_202!(a, b, c))
        .wrapping_add(u);
    a = a.rotate_left(30);

    c = c
        .wrapping_add(d.rotate_left(5))
        .wrapping_add(bool3ary_202!(e, a, b))
        .wrapping_add(v);
    e = e.rotate_left(30);

    b = b
        .wrapping_add(c.rotate_left(5))
        .wrapping_add(bool3ary_202!(d, e, a))
        .wrapping_add(w);
    d = d.rotate_left(30);

    u32x4(b, c, d, e)
}

/// Not an intrinsic, but helps emulate `llvm.x86.sha1rnds4` intrinsic.
#[ensures(result == rnds4p(abcd, msg))]
fn sha1rnds4p(abcd: u32x4, msg: u32x4) -> u32x4 {
    let u32x4(mut a, mut b, mut c, mut d) = abcd;
    let u32x4(t, u, v, w) = msg;
    let mut e = 0u32;

    macro_rules! bool3ary_150 {
        ($a:expr, $b:expr, $c:expr) => {
            ($a ^ $b ^ $c)
        };
    } // Parity, XOR, MD5H, SHA1P

    e = e
        .wrapping_add(a.rotate_left(5))
        .wrapping_add(bool3ary_150!(b, c, d))
        .wrapping_add(t);
    b = b.rotate_left(30);

    d = d
        .wrapping_add(e.rotate_left(5))
        .wrapping_add(bool3ary_150!(a, b, c))
        .wrapping_add(u);
    a = a.rotate_left(30);

    c = c
        .wrapping_add(d.rotate_left(5))
        .wrapping_add(bool3ary_150!(e, a, b))
        .wrapping_add(v);
    e = e.rotate_left(30);

    b = b
        .wrapping_add(c.rotate_left(5))
        .wrapping_add(bool3ary_150!(d, e, a))
        .wrapping_add(w);
    d = d.rotate_left(30);

    u32x4(b, c, d, e)
}

/// Not an intrinsic, but helps emulate `llvm.x86.sha1rnds4` intrinsic.
#[ensures(result == rnds4m(abcd, msg))]
fn sha1rnds4m(abcd: u32x4, msg: u32x4) -> u32x4 {
    let u32x4(mut a, mut b, mut c, mut d) = abcd;
    let u32x4(t, u, v, w) = msg;
    let mut e = 0u32;

    macro_rules! bool3ary_232 {
        ($a:expr, $b:expr, $c:expr) => {
            ($a & $b) ^ ($a & $c) ^ ($b & $c)
        };
    } // Majority, SHA1M

    e = e
        .wrapping_add(a.rotate_left(5))
        .wrapping_add(bool3ary_232!(b, c, d))
        .wrapping_add(t);
    b = b.rotate_left(30);

    d = d
        .wrapping_add(e.rotate_left(5))
        .wrapping_add(bool3ary_232!(a, b, c))
        .wrapping_add(u);
    a = a.rotate_left(30);

    c = c
        .wrapping_add(d.rotate_left(5))
        .wrapping_add(bool3ary_232!(e, a, b))
        .wrapping_add(v);
    e = e.rotate_left(30);

    b = b
        .wrapping_add(c.rotate_left(5))
        .wrapping_add(bool3ary_232!(d, e, a))
        .wrapping_add(w);
    d = d.rotate_left(30);

    u32x4(b, c, d, e)
}

impl Sha1State {
    #[ensures((^self).state@ == compress_code(self.state@, block@))]
    fn process(&mut self, block: &[u8; 64]) {
        let mut words = [0u32; 16];
        #[invariant(forall<k: Int> 0 <= k && k < produced.len() ==> produced[k].0@ == k)]
        #[invariant(forall<k: Int> 0 <= k && k < produced.len() ==> ^produced[k].1 == mw(block@, k))]
        for (i, word) in words.iter_mut().enumerate() {
            let off = i * 4;
            *word = (block[off + 3] as u32)
                | ((block[off + 2] as u32) << 8)
                | ((block[off + 1] as u32) << 16)
                | ((block[off] as u32) << 24);
        }
        proof_assert!(forall<k: Int> 0 <= k && k < 16 ==> words@[k] == mw(block@, k));
        macro_rules! schedule {
            ($v0:expr, $v1:expr, $v2:expr, $v3:expr) => {
                sha1msg2(sha1msg1($v0, $v1) ^ $v2, $v3)
            };
        }

        macro_rules! rounds4 {
            ($h0:ident, $h1:ident, $wk:expr, $i:expr) => {
                sha1_digest_round_x4($h0, sha1_first_half($h1, $wk), $i)
            };
        }

        // Rounds 0..20
        let mut h0 = u32x4(self.state[0], self.state[1], self.state[2], self.state[3]);
        let mut w0 = u32x4(words[0], words[1], words[2], words[3]);
        let mut h1 = sha1_digest_round_x4(h0, sha1_first_add(self.state[4], w0), 0);
        let mut w1 = u32x4(words[4], words[5], words[6], words[7]);
        h0 = rounds4!(h1, h0, w1, 0);
        let mut w2 = u32x4(words[8], words[9], words[10], words[11]);
        h1 = rounds4!(h0, h1, w2, 0);
        let mut w3 = u32x4(words[12], words[13], words[14], words[15]);
        h0 = rounds4!(h1, h0, w3, 0);
        let mut w4 = schedule!(w0, w1, w2, w3);
        h1 = rounds4!(h0, h1, w4, 0);

        // Rounds 20..40
        w0 = schedule!(w1, w2, w3, w4);
        h0 = rounds4!(h1, h0, w0, 1);
        w1 = schedule!(w2, w3, w4, w0);
        h1 = rounds4!(h0, h1, w1, 1);
        w2 = schedule!(w3, w4, w0, w1);
        h0 = rounds4!(h1, h0, w2, 1);
        w3 = schedule!(w4, w0, w1, w2);
        h1 = rounds4!(h0, h1, w3, 1);
        w4 = schedule!(w0, w1, w2, w3);
        h0 = rounds4!(h1, h0, w4, 1);

        // Rounds 40..60
        w0 = schedule!(w1, w2, w3, w4);
        h1 = rounds4!(h0, h1, w0, 2);
        w1 = schedule!(w2, w3, w4, w0);
        h0 = rounds4!(h1, h0, w1, 2);
        w2 = schedule!(w3, w4, w0, w1);
        h1 = rounds4!(h0, h1, w2, 2);
        w3 = schedule!(w4, w0, w1, w2);
        h0 = rounds4!(h1, h0, w3, 2);
        w4 = schedule!(w0, w1, w2, w3);
        h1 = rounds4!(h0, h1, w4, 2);

        // Rounds 60..80
        w0 = schedule!(w1, w2, w3, w4);
        h0 = rounds4!(h1, h0, w0, 3);
        w1 = schedule!(w2, w3, w4, w0);
        h1 = rounds4!(h0, h1, w1, 3);
        w2 = schedule!(w3, w4, w0, w1);
        h0 = rounds4!(h1, h0, w2, 3);
        w3 = schedule!(w4, w0, w1, w2);
        h1 = rounds4!(h0, h1, w3, 3);
        w4 = schedule!(w0, w1, w2, w3);
        h0 = rounds4!(h1, h0, w4, 3);

        let e = sha1_first(h1).rotate_left(30);
        let u32x4(a, b, c, d) = h0;

        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
    }
}

#[cfg(not(creusot))]
impl PartialEq for Blocks {
    fn eq(&self, other: &Blocks) -> bool {
        (self.len, &self.block[..]).eq(&(other.len, &other.block[..]))
    }
}

#[cfg(not(creusot))]
impl Ord for Blocks {
    fn cmp(&self, other: &Blocks) -> cmp::Ordering {
        (self.len, &self.block[..]).cmp(&(other.len, &other.block[..]))
    }
}

#[cfg(not(creusot))]
impl PartialOrd for Blocks {
    fn partial_cmp(&self, other: &Blocks) -> Option<cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(not(creusot))]
impl Eq for Blocks {}

#[cfg(not(creusot))]
impl hash::Hash for Blocks {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.len.hash(state);
        self.block.hash(state);
    }
}

impl Clone for Blocks {
    fn clone(&self) -> Blocks {
        Blocks { ..*self }
    }
}

/// Indicates that a digest couldn't be parsed.
#[derive(Copy, Clone)]
#[cfg_attr(not(creusot), derive(Hash, Eq, PartialEq, Ord, PartialOrd, Debug))]
pub struct DigestParseError(());

#[cfg(not(creusot))]
impl fmt::Display for DigestParseError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "not a valid sha1 hash")
    }
}

#[cfg(feature = "std")]
impl std::error::Error for DigestParseError {
    fn description(&self) -> &str {
        "not a valid sha1 hash"
    }
}

#[cfg(not(creusot))]
impl str::FromStr for Digest {
    type Err = DigestParseError;

    fn from_str(s: &str) -> Result<Digest, DigestParseError> {
        if s.len() != 40 {
            return Err(DigestParseError(()));
        }
        let mut rv: Digest = Default::default();
        for idx in 0..5 {
            rv.data.state[idx] =
                r#try!(u32::from_str_radix(&s[idx * 8..idx * 8 + 8], 16)
                    .map_err(|_| DigestParseError(())));
        }
        Ok(rv)
    }
}

#[cfg(not(creusot))]
impl fmt::Display for Digest {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for i in self.data.state.iter() {
            r#try!(write!(f, "{:08x}", i));
        }
        Ok(())
    }
}

#[cfg(not(creusot))]
impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "Digest {{ \"{}\" }}", self)
    }
}

#[cfg(feature = "serde")]
impl serde::ser::Serialize for Digest {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::ser::Serializer,
    {
        fn to_hex(num: u8) -> u8 {
            b"0123456789abcdef"[num as usize]
        }

        let mut hex_str = [0u8; 40];
        let mut c = 0;
        for state in self.data.state.iter() {
            for off in 0..4 {
                let byte = (state >> (8 * (3 - off))) as u8;
                hex_str[c] = to_hex(byte >> 4);
                hex_str[c + 1] = to_hex(byte & 0xf);
                c += 2;
            }
        }
        serializer.serialize_str(unsafe { str::from_utf8_unchecked(&hex_str[..]) })
    }
}

#[cfg(feature = "serde")]
impl<'de> serde::de::Deserialize<'de> for Digest {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::de::Deserializer<'de>,
    {
        struct V;

        impl<'de> serde::de::Visitor<'de> for V {
            type Value = Digest;

            fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
                formatter.write_str("SHA-1 hash")
            }

            fn visit_str<E>(self, value: &str) -> Result<Digest, E>
            where
                E: serde::de::Error,
            {
                value.parse().map_err(|_| {
                    serde::de::Error::invalid_value(serde::de::Unexpected::Str(value), &self)
                })
            }
        }

        deserializer.deserialize_str(V)
    }
}

#[rustfmt::skip]
#[cfg(test)]
mod tests {
    extern crate std;
    extern crate alloc;
    extern crate rand;
    extern crate openssl;

    use self::std::prelude::v1::*;

    use crate::Sha1;

    #[test]
    fn test_simple() {
        let mut m = Sha1::new();

        let tests = [
            ("The quick brown fox jumps over the lazy dog",
             "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12"),
            ("The quick brown fox jumps over the lazy cog",
             "de9f2c7fd25e1b3afad3e85a0bd17d9b100db4b3"),
            ("", "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
            ("testing\n", "9801739daae44ec5293d4e1f53d3f4d2d426d91c"),
            ("xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
             "025ecbd5d70f8fb3c5457cd96bab13fda305dc59"),
            ("xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
             "4300320394f7ee239bcdce7d3b8bcee173a0cd5c"),
            ("xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx",
             "cef734ba81a024479e09eb5a75b6ddae62e6abf1"),
        ];

        for &(s, ref h) in tests.iter() {
            let data = s.as_bytes();

            m.reset();
            m.update(data);
            let hh = m.digest().to_string();

            assert_eq!(hh.len(), h.len());
            assert_eq!(hh, *h);
        }
    }

    #[test]
    fn test_shortcuts() {
        let s = Sha1::from("The quick brown fox jumps over the lazy dog");
        assert_eq!(s.digest().to_string(), "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12");

        let s = Sha1::from(&b"The quick brown fox jumps over the lazy dog"[..]);
        assert_eq!(s.digest().to_string(), "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12");

        #[cfg(feature="alloc")] {
            let s = Sha1::from("The quick brown fox jumps over the lazy dog");
            assert_eq!(s.hexdigest(), "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12");
        }
    }

    #[test]
    fn test_multiple_updates() {
        let mut m = Sha1::new();

        m.reset();
        m.update("The quick brown ".as_bytes());
        m.update("fox jumps over ".as_bytes());
        m.update("the lazy dog".as_bytes());
        let hh = m.digest().to_string();


        let h = "2fd4e1c67a2d28fced849ee1bb76e7391b93eb12";
        assert_eq!(hh.len(), h.len());
        assert_eq!(hh, &*h);
    }

    #[test]
    fn test_sha1_loop() {
        let mut m = Sha1::new();
        let s = "The quick brown fox jumps over the lazy dog.";
        let n = 1000u64;

        for _ in 0..3 {
            m.reset();
            for _ in 0..n {
                m.update(s.as_bytes());
            }
            assert_eq!(m.digest().to_string(),
                       "7ca27655f67fceaa78ed2e645a81c7f1d6e249d2");
        }
    }

    #[test]
    fn spray_and_pray() {
        use self::rand::Rng;

        let mut rng = rand::thread_rng();
        let mut m = Sha1::new();
        let mut bytes = [0; 512];

        for _ in 0..20 {
            let ty = openssl::hash::MessageDigest::sha1();
            let mut r = openssl::hash::Hasher::new(ty).unwrap();
            m.reset();
            for _ in 0..50 {
                let len = rng.gen::<usize>() % bytes.len();
                rng.fill_bytes(&mut bytes[..len]);
                m.update(&bytes[..len]);
                r.update(&bytes[..len]).unwrap();
            }
            assert_eq!(r.finish().unwrap().as_ref(), &m.digest().bytes());
        }
    }

    #[test]
    #[cfg(feature="std")]
    fn test_parse() {
        use crate::Digest;
        use std::error::Error;
        let y: Digest = "2ef7bde608ce5404e97d5f042f95f89f1c232871".parse().unwrap();
        assert_eq!(y.to_string(), "2ef7bde608ce5404e97d5f042f95f89f1c232871");
        assert!("asdfasdf".parse::<Digest>().is_err());
        assert_eq!("asdfasdf".parse::<Digest>()
            .map_err(|x| x.description().to_string()).unwrap_err(), "not a valid sha1 hash");
    }
}

#[rustfmt::skip]
#[cfg(all(test, feature="serde"))]
mod serde_tests {
    extern crate std;
    extern crate serde_json;

    use self::std::prelude::v1::*;

    use crate::{Sha1, Digest};

    #[test]
    fn test_to_json() {
        let mut s = Sha1::new();
        s.update(b"Hello World!");
        let x = s.digest();
        let y = serde_json::to_vec(&x).unwrap();
        assert_eq!(y, &b"\"2ef7bde608ce5404e97d5f042f95f89f1c232871\""[..]);
    }

    #[test]
    fn test_from_json() {
        let y: Digest = serde_json::from_str("\"2ef7bde608ce5404e97d5f042f95f89f1c232871\"").unwrap();
        assert_eq!(y.to_string(), "2ef7bde608ce5404e97d5f042f95f89f1c232871");
    }
}
