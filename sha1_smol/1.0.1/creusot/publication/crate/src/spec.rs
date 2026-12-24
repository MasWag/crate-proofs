//! Proof-only logical domain for the sha1_smol 1.0.1 Creusot contracts.
//!
//! This module is compiled only under `cfg(creusot)`. It transcribes the
//! definitions of `../specification.md` ("Logical domain", "compress_code",
//! "FIPS byte-level observables" and "Representation relation"). Machine
//! integers in Pearlite are bit-vectors: `+` on `u32` is `wadd`, `^`, `&` and
//! `|` are bitwise, and `<<`/`>>` are logical shifts. `@` maps to `Int`.
//! It contains no executable code and no trusted item.

use crate::simd::u32x4;
use creusot_std::prelude::*;

// ---------------------------------------------------------------------------
// Words and quads
// ---------------------------------------------------------------------------

/// Keep intermediate equalities as named predicates in the generated VC.
#[logic(open, indirect)]
pub fn same4(x: u32x4, y: u32x4) -> bool {
    pearlite! { x == y }
}

/// `rotl(x, n) = ((x · 2^n) mod 2^32) + ⌊x / 2^(32−n)⌋` for `0 < n < 32`,
/// written as the disjoint bitwise union of the two shifted parts.
#[logic(open)]
pub fn rotl(x: u32, n: u32) -> u32 {
    pearlite! { (x << n) | (x >> (32u32 - n)) }
}

/// Lane-wise `wadd`.
#[logic(open)]
pub fn add4(a: u32x4, b: u32x4) -> u32x4 {
    pearlite! { u32x4(a.0 + b.0, a.1 + b.1, a.2 + b.2, a.3 + b.3) }
}

/// Lane-wise `⊕`.
#[logic(open)]
pub fn xor4(a: u32x4, b: u32x4) -> u32x4 {
    pearlite! { u32x4(a.0 ^ b.0, a.1 ^ b.1, a.2 ^ b.2, a.3 ^ b.3) }
}

// ---------------------------------------------------------------------------
// compress_code: lib.rs 253-505 as mathematics
// ---------------------------------------------------------------------------

/// `first(w) = w.0`.
#[logic(open)]
pub fn first(w: u32x4) -> u32 {
    pearlite! { w.0 }
}

/// `first_add(e, w) = (wadd(e, w.0), w.1, w.2, w.3)`.
#[logic(open)]
pub fn first_add(e: u32, w: u32x4) -> u32x4 {
    pearlite! { u32x4(e + w.0, w.1, w.2, w.3) }
}

/// `first_half(h, w) = first_add(rotl(h.0, 30), w)`.
#[logic(open)]
pub fn first_half(h: u32x4, w: u32x4) -> u32x4 {
    pearlite! { first_add(rotl(first(h), 30u32), w) }
}

/// `msg1(a, b) = xor4(a, (a.2, a.3, b.0, b.1))`.
#[logic(open)]
pub fn msg1(a: u32x4, b: u32x4) -> u32x4 {
    pearlite! { xor4(a, u32x4(a.2, a.3, b.0, b.1)) }
}

/// `msg2(a, b) = (w16, w17, w18, w19)`.
#[logic(open)]
pub fn msg2(a: u32x4, b: u32x4) -> u32x4 {
    pearlite! {
        let w16 = rotl(a.0 ^ b.1, 1u32);
        let w17 = rotl(a.1 ^ b.2, 1u32);
        let w18 = rotl(a.2 ^ b.3, 1u32);
        let w19 = rotl(a.3 ^ w16, 1u32);
        u32x4(w16, w17, w18, w19)
    }
}

/// `sched(v0, v1, v2, v3) = msg2(xor4(msg1(v0, v1), v2), v3)` (the `schedule!` macro).
#[logic(open)]
pub fn sched(v0: u32x4, v1: u32x4, v2: u32x4, v3: u32x4) -> u32x4 {
    pearlite! { msg2(xor4(msg1(v0, v1), v2), v3) }
}

/// `chC(x, y, z) = z ⊕ (x ∧ (y ⊕ z))` (`bool3ary_202`).
#[logic(open)]
pub fn ch_c(x: u32, y: u32, z: u32) -> u32 {
    pearlite! { z ^ (x & (y ^ z)) }
}

/// `parP(x, y, z) = x ⊕ y ⊕ z` (`bool3ary_150`).
#[logic(open)]
pub fn par_p(x: u32, y: u32, z: u32) -> u32 {
    pearlite! { x ^ y ^ z }
}

/// `majM(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)` (`bool3ary_232`).
#[logic(open)]
pub fn maj_m(x: u32, y: u32, z: u32) -> u32 {
    pearlite! { (x & y) ^ (x & z) ^ (y & z) }
}

/// The selected `g`: 0 = `chC`, 1 = `parP`, 2 = `majM`.
#[logic(open)]
pub fn g_sel(sel: Int, x: u32, y: u32, z: u32) -> u32 {
    pearlite! {
        if sel == 0 { ch_c(x, y, z) } else if sel == 1 { par_p(x, y, z) } else { maj_m(x, y, z) }
    }
}

/// `rnds4(g, (a, b, c, d), (t, u, v, w))`: the specification's sequential
/// computation, every `+` being `wadd`, each chain evaluated left to right.
#[logic(open)]
pub fn rnds4(sel: Int, abcd: u32x4, msg: u32x4) -> u32x4 {
    pearlite! {
        let a = abcd.0; let b = abcd.1; let c = abcd.2; let d = abcd.3;
        let t = msg.0; let u = msg.1; let v = msg.2; let w = msg.3;
        let e = 0u32;
        let e = e + rotl(a, 5u32) + g_sel(sel, b, c, d) + t;
        let b = rotl(b, 30u32);
        let d = d + rotl(e, 5u32) + g_sel(sel, a, b, c) + u;
        let a = rotl(a, 30u32);
        let c = c + rotl(d, 5u32) + g_sel(sel, e, a, b) + v;
        let e = rotl(e, 30u32);
        let b = b + rotl(c, 5u32) + g_sel(sel, d, e, a) + w;
        let d = rotl(d, 30u32);
        u32x4(b, c, d, e)
    }
}

/// `rnds4c = rnds4` with `g = chC`.
#[logic(open)]
pub fn rnds4c(abcd: u32x4, msg: u32x4) -> u32x4 {
    pearlite! { rnds4(0, abcd, msg) }
}

/// `rnds4p = rnds4` with `g = parP`.
#[logic(open)]
pub fn rnds4p(abcd: u32x4, msg: u32x4) -> u32x4 {
    pearlite! { rnds4(1, abcd, msg) }
}

/// `rnds4m = rnds4` with `g = majM`.
#[logic(open)]
pub fn rnds4m(abcd: u32x4, msg: u32x4) -> u32x4 {
    pearlite! { rnds4(2, abcd, msg) }
}

/// `KV_i = (K_i, K_i, K_i, K_i)`.
#[logic(open)]
pub fn kv(i: Int) -> u32x4 {
    pearlite! {
        if i == 0 { u32x4(0x5a827999u32, 0x5a827999u32, 0x5a827999u32, 0x5a827999u32) }
        else if i == 1 { u32x4(0x6ed9eba1u32, 0x6ed9eba1u32, 0x6ed9eba1u32, 0x6ed9eba1u32) }
        else if i == 2 { u32x4(0x8f1bbcdcu32, 0x8f1bbcdcu32, 0x8f1bbcdcu32, 0x8f1bbcdcu32) }
        else { u32x4(0xca62c1d6u32, 0xca62c1d6u32, 0xca62c1d6u32, 0xca62c1d6u32) }
    }
}

/// `round_x4(abcd, work, i)`. Only `0 ≤ i ≤ 3` is meaningful (the Rust
/// function requires it); the final branch is `i = 3`.
#[logic(open)]
pub fn round_x4(abcd: u32x4, work: u32x4, i: Int) -> u32x4 {
    pearlite! {
        if i == 0 { rnds4c(abcd, add4(work, kv(0))) }
        else if i == 1 { rnds4p(abcd, add4(work, kv(1))) }
        else if i == 2 { rnds4m(abcd, add4(work, kv(2))) }
        else { rnds4p(abcd, add4(work, kv(3))) }
    }
}

/// Big-endian word `j` of a block, in the operand order of lib.rs 431-434:
/// `B[4j+3] | B[4j+2]<<8 | B[4j+1]<<16 | B[4j]<<24`. The four parts occupy
/// disjoint bits, so this is `B[4j]·2^24 + B[4j+1]·2^16 + B[4j+2]·2^8 + B[4j+3]`.
#[logic(open)]
pub fn mw(b: Seq<u8>, j: Int) -> u32 {
    pearlite! {
        (b[4 * j + 3] as u32)
            | ((b[4 * j + 2] as u32) << 8u32)
            | ((b[4 * j + 1] as u32) << 16u32)
            | ((b[4 * j] as u32) << 24u32)
    }
}

/// `compress_code(H, B)`: the unrolled release sequence (lib.rs 449-504),
/// with `h0`/`h1` alternating as `x_k` and `w0 … w4` cycling as `v_k`.
#[logic(open)]
pub fn compress_code(h: Seq<u32>, b: Seq<u8>) -> Seq<u32> {
    pearlite! {
        // Rounds 0..20
        let h0 = u32x4(h[0], h[1], h[2], h[3]);
        let w0 = u32x4(mw(b, 0), mw(b, 1), mw(b, 2), mw(b, 3));
        let h1 = round_x4(h0, first_add(h[4], w0), 0);
        let w1 = u32x4(mw(b, 4), mw(b, 5), mw(b, 6), mw(b, 7));
        let h0 = round_x4(h1, first_half(h0, w1), 0);
        let w2 = u32x4(mw(b, 8), mw(b, 9), mw(b, 10), mw(b, 11));
        let h1 = round_x4(h0, first_half(h1, w2), 0);
        let w3 = u32x4(mw(b, 12), mw(b, 13), mw(b, 14), mw(b, 15));
        let h0 = round_x4(h1, first_half(h0, w3), 0);
        let w4 = sched(w0, w1, w2, w3);
        let h1 = round_x4(h0, first_half(h1, w4), 0);
        // Rounds 20..40
        let w0 = sched(w1, w2, w3, w4);
        let h0 = round_x4(h1, first_half(h0, w0), 1);
        let w1 = sched(w2, w3, w4, w0);
        let h1 = round_x4(h0, first_half(h1, w1), 1);
        let w2 = sched(w3, w4, w0, w1);
        let h0 = round_x4(h1, first_half(h0, w2), 1);
        let w3 = sched(w4, w0, w1, w2);
        let h1 = round_x4(h0, first_half(h1, w3), 1);
        let w4 = sched(w0, w1, w2, w3);
        let h0 = round_x4(h1, first_half(h0, w4), 1);
        // Rounds 40..60
        let w0 = sched(w1, w2, w3, w4);
        let h1 = round_x4(h0, first_half(h1, w0), 2);
        let w1 = sched(w2, w3, w4, w0);
        let h0 = round_x4(h1, first_half(h0, w1), 2);
        let w2 = sched(w3, w4, w0, w1);
        let h1 = round_x4(h0, first_half(h1, w2), 2);
        let w3 = sched(w4, w0, w1, w2);
        let h0 = round_x4(h1, first_half(h0, w3), 2);
        let w4 = sched(w0, w1, w2, w3);
        let h1 = round_x4(h0, first_half(h1, w4), 2);
        // Rounds 60..80
        let w0 = sched(w1, w2, w3, w4);
        let h0 = round_x4(h1, first_half(h0, w0), 3);
        let w1 = sched(w2, w3, w4, w0);
        let h1 = round_x4(h0, first_half(h1, w1), 3);
        let w2 = sched(w3, w4, w0, w1);
        let h0 = round_x4(h1, first_half(h0, w2), 3);
        let w3 = sched(w4, w0, w1, w2);
        let h1 = round_x4(h0, first_half(h1, w3), 3);
        let w4 = sched(w0, w1, w2, w3);
        let h0 = round_x4(h1, first_half(h0, w4), 3);

        let e = rotl(first(h1), 30u32);
        seq![h[0] + h0.0, h[1] + h0.1, h[2] + h0.2, h[3] + h0.3, h[4] + e]
    }
}

/// `H0`.
#[logic(open)]
pub fn h0() -> Seq<u32> {
    pearlite! { seq![0x67452301u32, 0xefcdab89u32, 0x98badcfeu32, 0x10325476u32, 0xc3d2e1f0u32] }
}

/// `hashBlocks_code(H, bs)`: left fold of `compress_code` over `bs`
/// (defined by peeling the last block).
#[logic(open)]
#[variant(bs.len())]
pub fn hash_blocks(h: Seq<u32>, bs: Seq<Seq<u8>>) -> Seq<u32> {
    pearlite! {
        if bs.len() <= 0 { h }
        else { compress_code(hash_blocks(h, bs.subsequence(0, bs.len() - 1)), bs[bs.len() - 1]) }
    }
}

// ---------------------------------------------------------------------------
// Byte-level observables
// ---------------------------------------------------------------------------

/// `blocksOf(l)`: the `⌊|l|/64⌋` complete blocks of `l`.
#[logic(open)]
pub fn blocks_of(l: Seq<u8>) -> Seq<Seq<u8>> {
    pearlite! { Seq::create(l.len() / 64, |i: Int| l.subsequence(64 * i, 64 * i + 64)) }
}

/// `inDomain(m) ⇔ 8·|m| < 2^64`.
#[logic(open)]
pub fn in_domain(m: Seq<u8>) -> bool {
    pearlite! { 8 * m.len() < 18446744073709551616 }
}

/// `be64(v)`: the 8 big-endian bytes of the 64-bit value `v`.
#[logic(open)]
pub fn be64(v: u64) -> Seq<u8> {
    pearlite! {
        seq![(v >> 56u64) as u8, (v >> 48u64) as u8, (v >> 40u64) as u8, (v >> 32u64) as u8,
             (v >> 24u64) as u8, (v >> 16u64) as u8, (v >> 8u64) as u8, (v >> 0u64) as u8]
    }
}

/// `k = (56 + 64 − (|m|+1) mod 64) mod 64`, the number of zero bytes.
#[logic(open)]
pub fn pad_zeros(len: Int) -> Int {
    pearlite! { (56 + 64 - (len + 1) % 64) % 64 }
}

/// `pad(m) = m ++ [0x80] ++ zeros(k) ++ be64(8·|m|)`. The bit length is
/// passed as the `u64` `bits` with `bits@ = 8·|m|`, which exists and is
/// unique exactly under `inDomain(m)`.
#[logic(open)]
pub fn pad(m: Seq<u8>, bits: u64) -> Seq<u8> {
    pearlite! { m.push_back(0x80u8).concat(zeros(pad_zeros(m.len()))).concat(be64(bits)) }
}

/// `zeros(k)`: `k` zero bytes.
#[logic(open)]
pub fn zeros(k: Int) -> Seq<u8> {
    pearlite! { Seq::create(k, |_i: Int| 0u8) }
}

/// `digestBytes(H)`: the 20 bytes `H[0] … H[4]`, each word big-endian.
#[logic(open)]
pub fn digest_bytes(h: Seq<u32>) -> Seq<u8> {
    pearlite! {
        seq![(h[0] >> 24u32) as u8, (h[0] >> 16u32) as u8, (h[0] >> 8u32) as u8, (h[0] >> 0u32) as u8,
             (h[1] >> 24u32) as u8, (h[1] >> 16u32) as u8, (h[1] >> 8u32) as u8, (h[1] >> 0u32) as u8,
             (h[2] >> 24u32) as u8, (h[2] >> 16u32) as u8, (h[2] >> 8u32) as u8, (h[2] >> 0u32) as u8,
             (h[3] >> 24u32) as u8, (h[3] >> 16u32) as u8, (h[3] >> 8u32) as u8, (h[3] >> 0u32) as u8,
             (h[4] >> 24u32) as u8, (h[4] >> 16u32) as u8, (h[4] >> 8u32) as u8, (h[4] >> 0u32) as u8]
    }
}

// ---------------------------------------------------------------------------
// Streaming: closure chaining
// ---------------------------------------------------------------------------

/// `Chain(f, cs, g)`: closure states `f = f_0, …, f_|cs| = g` with
/// `f_j.postcondition_mut((b_j,), f_{j+1}, ())` and `b_j@ = cs[j]`
/// (defined by peeling the last call).
#[logic(open, prophetic)]
#[variant(cs.len())]
pub fn chain<F: FnMut(&[u8; 64])>(f: F, cs: Seq<Seq<u8>>, g: F) -> bool {
    pearlite! {
        if cs.len() <= 0 { f == g }
        else {
            exists<h: F, b: &[u8; 64]>
                chain(f, cs.subsequence(0, cs.len() - 1), h)
                && b@ == cs[cs.len() - 1]
                && h.postcondition_mut((b,), g, ())
        }
    }
}

// ---------------------------------------------------------------------------
// Representation relation
// ---------------------------------------------------------------------------

/// `Rep_code(s, m)`: `Sha1Spec.Absorbed` with `compress_code` for `compress`.
/// `ext_eq` is creusot-std's extensional sequence equality, equivalent to `==`.
#[logic(open(crate))]
pub fn rep(s: crate::Sha1, m: Seq<u8>) -> bool {
    pearlite! {
        s.blocks.len@ < 64
        && s.len@ % 64 == 0
        && m.len() == s.len@ + s.blocks.len@
        && m.subsequence(s.len@, m.len()).ext_eq(s.blocks.block@.subsequence(0, s.blocks.len@))
        && s.state.state@.ext_eq(hash_blocks(h0(), blocks_of(m.subsequence(0, s.len@))))
    }
}

/// `Reachable(s) ⇔ ∃ m. Rep_code(s, m)`.
#[logic(open(crate))]
pub fn reachable(s: crate::Sha1) -> bool {
    pearlite! { exists<m: Seq<u8>> rep(s, m) }
}

// ---------------------------------------------------------------------------
// Checked lemmas (proved by the run; no assumptions)
// ---------------------------------------------------------------------------

/// Removing the last element of `bs.push_back(b)` gives back `bs`.
#[logic]
#[ensures(bs.push_back(b).subsequence(0, bs.len()).ext_eq(bs))]
pub fn lemma_push_back_prefix<T>(bs: Seq<T>, b: T) {}

/// `hashBlocks_code` of a sequence extended by one block.
#[logic]
#[ensures(hash_blocks(h, bs.push_back(b)) == compress_code(hash_blocks(h, bs), b))]
pub fn lemma_hash_blocks_snoc(h: Seq<u32>, bs: Seq<Seq<u8>>, b: Seq<u8>) {
    lemma_push_back_prefix(bs, b)
}

/// The blocks of `x ++ t`, block by block, when `|x| ≡ 0 (mod 64)` and `|t| = 64`.
#[logic]
#[requires(x.len() % 64 == 0)]
#[requires(t.len() == 64)]
#[ensures(forall<i: Int> 0 <= i && i < x.len() / 64 ==>
    x.concat(t).subsequence(64 * i, 64 * i + 64).ext_eq(x.subsequence(64 * i, 64 * i + 64)))]
#[ensures(x.concat(t).subsequence(x.len(), x.len() + 64).ext_eq(t))]
pub fn lemma_blocks_snoc_elems(x: Seq<u8>, t: Seq<u8>) {}

/// `blocksOf(x ++ t) = blocksOf(x) ++ [t]` when `|x| ≡ 0 (mod 64)` and `|t| = 64`.
#[logic]
#[requires(x.len() % 64 == 0)]
#[requires(t.len() == 64)]
#[ensures(blocks_of(x.concat(t)).ext_eq(blocks_of(x).push_back(t)))]
pub fn lemma_blocks_snoc(x: Seq<u8>, t: Seq<u8>) {
    lemma_blocks_snoc_elems(x, t)
}

/// One final block: if `pad = a ++ t`, the digest state is one compression of `t`.
#[logic]
#[requires(a.len() % 64 == 0)]
#[requires(t.len() == 64)]
#[requires(padded == a.concat(t))]
#[ensures(compress_code(hash_blocks(h, blocks_of(a)), t) == hash_blocks(h, blocks_of(padded)))]
pub fn lemma_final_one(h: Seq<u32>, a: Seq<u8>, t: Seq<u8>, padded: Seq<u8>) {
    pearlite! {
        lemma_blocks_snoc(a, t);
        lemma_hash_blocks_snoc(h, blocks_of(a), t)
    }
}

/// Two final blocks: if `pad = (a ++ t1) ++ t2`, two compressions.
#[logic]
#[requires(a.len() % 64 == 0)]
#[requires(t1.len() == 64)]
#[requires(t2.len() == 64)]
#[requires(padded == a.concat(t1).concat(t2))]
#[ensures(compress_code(compress_code(hash_blocks(h, blocks_of(a)), t1), t2)
    == hash_blocks(h, blocks_of(padded)))]
pub fn lemma_final_two(h: Seq<u32>, a: Seq<u8>, t1: Seq<u8>, t2: Seq<u8>, padded: Seq<u8>) {
    pearlite! {
        lemma_blocks_snoc(a, t1);
        lemma_hash_blocks_snoc(h, blocks_of(a), t1);
        lemma_blocks_snoc(a.concat(t1), t2);
        lemma_hash_blocks_snoc(h, blocks_of(a.concat(t1)), t2)
    }
}

/// `pad(a ++ b)` regrouped around the absorbed prefix `a`.
#[logic]
#[requires(m == a.concat(b))]
#[ensures(pad(m, bits).ext_eq(
    a.concat(b.push_back(0x80u8).concat(zeros(pad_zeros(m.len()))).concat(be64(bits)))))]
pub fn lemma_pad_split(m: Seq<u8>, a: Seq<u8>, b: Seq<u8>, bits: u64) {}

/// `m = m[..l] ++ m[l..]`.
#[logic]
#[requires(0 <= l && l <= m.len())]
#[ensures(m.ext_eq(m.subsequence(0, l).concat(m.subsequence(l, m.len()))))]
pub fn lemma_split_at(m: Seq<u8>, l: Int) {}

/// The number of padding zeros for `|m| = 64·q + bl` with `0 ≤ bl < 64`.
#[logic]
#[requires(0 <= q)]
#[requires(0 <= bl && bl < 64)]
#[ensures(bl < 56 ==> pad_zeros(64 * q + bl) == 55 - bl)]
#[ensures(56 <= bl ==> pad_zeros(64 * q + bl) == 119 - bl)]
pub fn lemma_pad_zeros(q: Int, bl: Int) {}
