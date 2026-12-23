
// ---------------------------------------------------------------------------
// Verification adaptation (add-only; NOT part of the sha1_smol 1.0.1 release).
//
// The pinned Charon/Aeneas cannot translate four constructs in the release
// bodies of `Sha1::update`, `Sha1::digest`, `Sha1::from` and the comparison
// impls: the raw-pointer cast in `as_block`, `<[u8]>::clone_from_slice` and
// `<[u8]>::chunks` (no backend model), the `FnMut` closure of `Sha1::update`
// (mutable borrows captured in a closure), and the tuple/array comparison
// impls (no backend model). Every item below mirrors one release body and names
// the substitution it makes; the release items above are unchanged.
// ---------------------------------------------------------------------------
#[doc(hidden)]
#[allow(missing_docs)]
pub mod adapted {
    use super::{sha1_digest_round_x4, sha1_first, sha1_first_add, sha1_first_half, sha1msg1, sha1msg2};
    use super::{Blocks, Digest, Sha1, Sha1State};
    use crate::simd::u32x4;
    use core::cmp;
    use core::convert::TryFrom;

    /// Release `as_block` (lib.rs:92): same length assertion; the raw-pointer
    /// cast is replaced by the checked slice-to-array-reference conversion,
    /// which cannot fail after the assertion.
    #[inline(always)]
    pub fn as_block_adapted(input: &[u8]) -> &[u8; 64] {
        assert!(input.len() == 64);
        match <&[u8; 64]>::try_from(input) {
            Ok(arr) => arr,
            Err(_) => panic!(),
        }
    }

    impl Sha1State {
        /// Release `Sha1State::process` (lib.rs:427), copied verbatim except
        /// that the word-parsing loop `for (i, word) in
        /// words.iter_mut().enumerate()` is written as an index loop over the
        /// same sixteen words (the generated Lean for the `IterMut`/`Enumerate`
        /// loop does not type-check against the pinned Aeneas library).
        pub fn process_adapted(&mut self, block: &[u8; 64]) {
            let mut words = [0u32; 16];
            let mut i = 0;
            while i < 16 {
                let off = i * 4;
                words[i] = (block[off + 3] as u32)
                    | ((block[off + 2] as u32) << 8)
                    | ((block[off + 1] as u32) << 16)
                    | ((block[off] as u32) << 24);
                i += 1;
            }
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

    /// Release `Blocks::input` (lib.rs:218) instantiated with the closure of
    /// `Sha1::update` (lib.rs:139), whose body `*len += block.len() as u64;
    /// state.process(block)` is inlined at both call sites. Substitutions:
    /// `clone_from_slice` on `u8` by `copy_from_slice` (same copy, same panic
    /// condition); `for chunk in input.chunks(64)` by an index loop over the
    /// same chunks; `assert_eq!(self.len, 0)` by `assert!(blocks.len == 0)`
    /// (same panic condition, different message); `as_block` by
    /// `as_block_adapted`; `Sha1State::process` by `process_adapted`.
    pub fn input_adapted(blocks: &mut Blocks, mut input: &[u8], len: &mut u64, state: &mut Sha1State) {
        if blocks.len > 0 {
            let l = blocks.len as usize;
            let amt = cmp::min(input.len(), blocks.block.len() - l);
            blocks.block[l..l + amt].copy_from_slice(&input[..amt]);
            if l + amt == blocks.block.len() {
                *len += blocks.block.len() as u64;
                state.process_adapted(&blocks.block);
                blocks.len = 0;
                input = &input[amt..];
            } else {
                blocks.len += amt as u32;
                return;
            }
        }
        assert!(blocks.len == 0);
        let mut off = 0;
        while off < input.len() {
            let n = cmp::min(64, input.len() - off);
            let chunk = &input[off..off + n];
            if chunk.len() == 64 {
                let block = as_block_adapted(chunk);
                *len += block.len() as u64;
                state.process_adapted(block);
            } else {
                blocks.block[..chunk.len()].copy_from_slice(chunk);
                blocks.len = chunk.len() as u32;
            }
            off += n;
        }
    }

    impl Sha1 {
        /// Release `Sha1::update` (lib.rs:139) with `Blocks::input` and its
        /// closure replaced by `input_adapted`.
        pub fn update_adapted(&mut self, data: &[u8]) {
            input_adapted(&mut self.blocks, data, &mut self.len, &mut self.state)
        }

        /// Release `Sha1::from` (lib.rs:125) calling `update_adapted`.
        pub fn from_adapted<D: AsRef<[u8]>>(data: D) -> Sha1 {
            let mut rv = Sha1::new();
            rv.update_adapted(data.as_ref());
            rv
        }

        /// Release `Sha1::digest` (lib.rs:149): `clone_from_slice` on `u8` by
        /// `copy_from_slice`, `as_block` by `as_block_adapted`,
        /// `Sha1State::process` by `process_adapted`.
        pub fn digest_adapted(&self) -> Digest {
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
            last[..blocklen].copy_from_slice(&self.blocks.block[..blocklen]);
            last[blocklen] = 0x80;

            if blocklen < 56 {
                last[56..64].copy_from_slice(&extra);
                state.process_adapted(as_block_adapted(&last[0..64]));
            } else {
                last[120..128].copy_from_slice(&extra);
                state.process_adapted(as_block_adapted(&last[0..64]));
                state.process_adapted(as_block_adapted(&last[64..128]));
            }

            Digest { data: state }
        }
    }

    /// Release `<Blocks as PartialEq>::eq` (lib.rs:509): the tuple comparison
    /// `(self.len, &self.block[..]).eq(&(other.len, &other.block[..]))` written
    /// as the component-wise conjunction the tuple impl performs.
    pub fn blocks_eq_adapted(a: &Blocks, b: &Blocks) -> bool {
        a.len == b.len && a.block[..] == b.block[..]
    }

    /// Derived `<Sha1 as PartialEq>::eq` (lib.rs:55): field-wise conjunction in
    /// declaration order, with `blocks_eq_adapted` for the `Blocks` field.
    pub fn sha1_eq_adapted(a: &Sha1, b: &Sha1) -> bool {
        a.state == b.state && blocks_eq_adapted(&a.blocks, &b.blocks) && a.len == b.len
    }

    /// Derived `<Digest as Ord>::cmp` (lib.rs:82) through the derived
    /// `<Sha1State as Ord>::cmp` (lib.rs:67); the `[u32; 5]` comparison is
    /// written as the lexicographic element loop the array impl performs.
    pub fn digest_cmp_adapted(a: &Digest, b: &Digest) -> cmp::Ordering {
        let mut i = 0;
        while i < 5 {
            if a.data.state[i] < b.data.state[i] {
                return cmp::Ordering::Less;
            }
            if a.data.state[i] > b.data.state[i] {
                return cmp::Ordering::Greater;
            }
            i += 1;
        }
        cmp::Ordering::Equal
    }

    /// Native differential comparison of every adapted item with its release
    /// counterpart (finite evidence for the correspondence; not a proof).
    #[cfg(test)]
    mod differential {
        extern crate std;
        use super::*;
        use self::std::vec::Vec;

        struct XorShift(u64);
        impl XorShift {
            fn next(&mut self) -> u64 {
                let mut x = self.0;
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                self.0 = x;
                x
            }
        }

        fn same(a: &Sha1, b: &Sha1) -> bool {
            a.state.state == b.state.state
                && a.len == b.len
                && a.blocks.len == b.blocks.len
                && a.blocks.block[..] == b.blocks.block[..]
        }

        #[test]
        fn update_digest_from_eq_cmp_agree() {
            let mut rng = XorShift(0x9E37_79B9_7F4A_7C15);
            let mut data = Vec::new();
            for _ in 0..600 {
                data.push(rng.next() as u8);
            }
            let mut checked = 0u64;
            for round in 0..4000u64 {
                let mut release = Sha1::new();
                let mut adapted = Sha1::new();
                let calls = (rng.next() % 6) as usize;
                for _ in 0..calls {
                    let start = (rng.next() % 600) as usize;
                    let max = 600 - start;
                    let len = if round % 3 == 0 { (rng.next() % 130) as usize } else { (rng.next() % 300) as usize };
                    let len = cmp::min(len, max);
                    release.update(&data[start..start + len]);
                    adapted.update_adapted(&data[start..start + len]);
                    assert!(same(&release, &adapted));
                    assert_eq!(release.digest(), adapted.digest_adapted());
                    checked += 1;
                }
                let n = (rng.next() % 300) as usize;
                assert!(same(&Sha1::from(&data[..n]), &Sha1::from_adapted(&data[..n])));
                let other = if rng.next() % 2 == 0 { release.clone() } else { Sha1::from(&data[..n]) };
                assert_eq!(release == other, sha1_eq_adapted(&release, &other));
                let mut reset = release.clone();
                reset.reset();
                assert_eq!(reset == Sha1::new(), sha1_eq_adapted(&reset, &Sha1::new()));
                let d1 = release.digest();
                let d2 = if rng.next() % 4 == 0 { d1 } else { other.digest() };
                assert_eq!(d1.cmp(&d2), digest_cmp_adapted(&d1, &d2));
            }
            // Every boundary of a single update and of two-call splits up to 200 bytes.
            for total in 0..200usize {
                for split in 0..=total {
                    let mut release = Sha1::new();
                    release.update(&data[..split]);
                    release.update(&data[split..total]);
                    let mut adapted = Sha1::new();
                    adapted.update_adapted(&data[..split]);
                    adapted.update_adapted(&data[split..total]);
                    assert!(same(&release, &adapted));
                    assert_eq!(release.digest(), adapted.digest_adapted());
                    checked += 1;
                }
            }
            // process_adapted against process on pseudo-random states and blocks.
            for _ in 0..2000 {
                let mut block = [0u8; 64];
                for b in block.iter_mut() {
                    *b = rng.next() as u8;
                }
                let mut s1 = Sha1State { state: [rng.next() as u32, rng.next() as u32, rng.next() as u32, rng.next() as u32, rng.next() as u32] };
                let mut s2 = s1;
                s1.process(&block);
                s2.process_adapted(&block);
                assert!(s1 == s2);
            }
            // Equal-word digests that differ in one word, in each position.
            for i in 0..5 {
                for delta in [1u32, 0x8000_0000] {
                    let a = Digest::default();
                    let mut b = Digest::default();
                    b.data.state[i] = b.data.state[i].wrapping_add(delta);
                    assert_eq!(a.cmp(&b), digest_cmp_adapted(&a, &b));
                    assert_eq!(b.cmp(&a), digest_cmp_adapted(&b, &a));
                }
            }
            std::println!("adapted differential: {} update/digest comparisons agree", checked);
        }
    }

    // ---- Round 2 additions (appended so earlier source spans are unchanged) ----

    impl Sha1 {
        /// Release `Sha1::from` (lib.rs:125) instantiated at `D = &[u8]`, whose
        /// `<&[u8] as AsRef<[u8]>>::as_ref` returns the slice itself; that
        /// identity call is inlined, then `update_adapted` as in `from_adapted`.
        pub fn from_slice_adapted(data: &[u8]) -> Sha1 {
            let mut rv = Sha1::new();
            rv.update_adapted(data);
            rv
        }
    }

    /// Derived `<Digest as PartialOrd>::partial_cmp` (lib.rs:82):
    /// `Some(cmp)`, with `cmp` as `digest_cmp_adapted`.
    pub fn digest_partial_cmp_adapted(a: &Digest, b: &Digest) -> Option<cmp::Ordering> {
        Some(digest_cmp_adapted(a, b))
    }

    /// Release `<Blocks as Ord>::cmp` (lib.rs:514): the tuple order on
    /// `(self.len, &self.block[..])` written out as `len` first, then the
    /// lexicographic byte loop of the slice order (both slices have 64 bytes).
    pub fn blocks_cmp_adapted(a: &Blocks, b: &Blocks) -> cmp::Ordering {
        if a.len < b.len {
            return cmp::Ordering::Less;
        }
        if a.len > b.len {
            return cmp::Ordering::Greater;
        }
        let mut i = 0;
        while i < 64 {
            if a.block[i] < b.block[i] {
                return cmp::Ordering::Less;
            }
            if a.block[i] > b.block[i] {
                return cmp::Ordering::Greater;
            }
            i += 1;
        }
        cmp::Ordering::Equal
    }

    /// Derived `<Sha1 as Ord>::cmp` (lib.rs:55): fields in declaration order.
    /// The derived `Sha1State` order is the derived `Digest` order on the same
    /// field (both compare `[u32; 5]`), so it reuses `digest_cmp_adapted`.
    pub fn sha1_cmp_adapted(a: &Sha1, b: &Sha1) -> cmp::Ordering {
        match digest_cmp_adapted(&Digest { data: a.state }, &Digest { data: b.state }) {
            cmp::Ordering::Equal => {}
            o => return o,
        }
        match blocks_cmp_adapted(&a.blocks, &b.blocks) {
            cmp::Ordering::Equal => {}
            o => return o,
        }
        if a.len < b.len {
            cmp::Ordering::Less
        } else if a.len > b.len {
            cmp::Ordering::Greater
        } else {
            cmp::Ordering::Equal
        }
    }

    /// Derived `<Sha1 as PartialOrd>::partial_cmp` (lib.rs:55): `Some(cmp)`.
    pub fn sha1_partial_cmp_adapted(a: &Sha1, b: &Sha1) -> Option<cmp::Ordering> {
        Some(sha1_cmp_adapted(a, b))
    }

    #[cfg(test)]
    mod differential_round2 {
        extern crate std;
        use super::*;
        use self::std::vec::Vec;

        #[test]
        fn from_slice_and_orders_agree() {
            let mut x: u64 = 0x2545_F491_4F6C_DD1D;
            let mut next = || {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x
            };
            let data: Vec<u8> = (0..300).map(|_| next() as u8).collect();
            let mut hashers = Vec::new();
            for n in 0..140usize {
                let a = Sha1::from(&data[..n]);
                let b = Sha1::from_slice_adapted(&data[..n]);
                assert!(a.state.state == b.state.state && a.len == b.len
                    && a.blocks.len == b.blocks.len && a.blocks.block[..] == b.blocks.block[..]);
                hashers.push(a);
                let mut r = Sha1::from(&data[n..n + 3]);
                r.reset();
                hashers.push(r);
                let mut s = Sha1::new();
                s.update(&data[..n / 2]);
                s.update(&data[n / 2..n]);
                hashers.push(s);
            }
            for a in hashers.iter() {
                for b in hashers.iter().step_by(7) {
                    assert_eq!(a.cmp(b), sha1_cmp_adapted(a, b));
                    assert_eq!(a.partial_cmp(b), sha1_partial_cmp_adapted(a, b));
                    let (da, db) = (a.digest(), b.digest());
                    assert_eq!(da.partial_cmp(&db), digest_partial_cmp_adapted(&da, &db));
                }
            }
            std::println!("adapted round 2 differential: from_slice and orders agree");
        }
    }
}
