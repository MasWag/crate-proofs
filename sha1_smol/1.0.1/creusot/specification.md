# sha1_smol 1.0.1 Creusot contracts

The specification role wrote this document on 2026-12-15. It was written independently of any Creusot proof. It specifies the parts of `sha1_smol` 1.0.1 that the Aeneas profile cannot cover on the release structure. These are the generic-closure streaming path, finalization, the `from` instances and `FromStr for Digest`. All targets are proved with Creusot 0.14.0 against the release code structure. The Aeneas specification ([../aeneas/profiles/default/specification.md](../aeneas/profiles/default/specification.md)) and its Lean model `Sha1Spec` remain the reference for FIPS 180-4. This document reuses their observables. The one exception is that it replaces the FIPS compression function by `compress_code`, a transcription of the release round code (see [Cross-tool composition](#cross-tool-composition)).

Contracts state intended behaviour. They must not be weakened to make a goal pass. Where the release is known not to meet an intended contract, this document says so and states a separate, precise release-behaviour contract alongside it. The intended contract is not replaced.

## Scope, inputs and permitted adaptations

* Source: the checksum-pinned crates.io archive (`../source.lock.json`), `src/lib.rs` and `src/simd.rs`.
* Build: target `aarch64-apple-darwin`, no optional features. `usize` is `u64`.
* Verifier: Creusot 0.14.0 with `creusot_std`.
* The proof runs on an **annotated copy** of the release. Annotations include `#[requires]`, `#[ensures]`, `#[invariant]`, `#[variant]`, logic functions, ghost code, closure contracts and `extern crate creusot_std`. Annotations must not change run-time behaviour.
* Probes found that the unchanged release is rejected by Creusot, so the following minimal code adaptations are permitted. Each must be disclosed in a correspondence record that lists the release span, the replacement, and the argument that the run-time behaviour is identical for all inputs.

| ID | Release construct | Permitted replacement | Required equivalence |
| --- | --- | --- | --- |
| A1 | `as_block`: `assert!(input.len() == 64)` then raw-pointer deref (`&*(ptr as *const [u8; 64])`), which Creusot rejects as "Dereference of a raw pointer is forbidden" | `<&[u8; 64]>::try_from(input)` followed by `unwrap`/`expect` | Panics exactly when `input.len() != 64`. Otherwise returns a reference to an array whose 64 elements are `input`'s. |
| A2 | `for chunk in input.chunks(64)` in `Blocks::input` (no `IteratorSpec` for `Chunks`) | An index loop producing the same chunks, or a ledgered standard-library model of `chunks` (see the standard-library models section) | Same chunks, same order: `input[64k .. min(64k+64, len)]` for `k = 0, 1, …` while `64k < len`. |
| A3 | `clone_from_slice` on `[u8]` (in `Blocks::input` and `Sha1::digest`) | `copy_from_slice`, or a ledgered model of `clone_from_slice` | For `u8` (`Copy`, `Clone` = copy), the destination receives the source elements. Both panic exactly when the lengths differ. |
| A4 | Range indexing of arrays and slices (`[a..b]`, `[..n]`, `[n..]`, including `IndexMut`) | Unchanged code under a ledgered model | See the standard-library models section. |

No other change to executable code is permitted. In particular, the following must stay as they are:

* the generic closure parameter `F: FnMut(&[u8; 64])` of `Blocks::input`;
* the closure in `Sha1::update`, which captures `&mut self.len` and `&mut self.state`;
* the round structure of `Sha1State::process`;
* the SIMD-emulating helpers.

**Creusot targets.** The proofs cover the following functions:

* `Sha1State::process`;
* the private helpers it calls (`sha1_first`, `sha1_first_add`, `sha1_first_half`, `sha1msg1`, `sha1msg2`, `sha1rnds4c`, `sha1rnds4p`, `sha1rnds4m`, `sha1_digest_round_x4`), plus `u32x4` `Add` and `BitXor`;
* `as_block`;
* `Blocks::input`;
* `Sha1::new`, `Sha1::reset`, `Sha1::update`, `Sha1::digest` and `Sha1::from`;
* `Digest::bytes`, optionally;
* `<Digest as FromStr>::from_str`.

Derived comparison traits are not Creusot targets. Their contracts are in the Aeneas specification (C-SHA1-ORD and related).

## Logical domain

* **Words.** Write `W32` for integers in `[0, 2^32)`, equivalently the value `x@` of a `u32`. The operations are:
  * `wadd(x, y) = (x + y) mod 2^32`;
  * `rotl(x, n) = ((x · 2^n) mod 2^32) + ⌊x / 2^(32−n)⌋` for `0 < n < 32`;
  * `⊕`, `∧` and `¬`, which are bitwise on 32-bit values.

  A Pearlite encoding may use bitvectors or integers. The reviewer checks that it denotes these functions.
* **Quads.** A `u32x4(x0, x1, x2, x3)` is observed as the 4-tuple of its lane values. `add4` and `xor4` are lane-wise `wadd` and `⊕`.
* **Bytes.** Byte sequences are `Seq<u8>`, observed as integers in `[0, 256)`. `s[a..b]` is the subsequence, and `++` is concatenation.
* **Hash values.** A hash value `H` is a sequence of five `W32`, the view of `[u32; 5]`. `H0 = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]`.

## compress_code: the release round code as mathematics

These logic functions transcribe `lib.rs` lines 253–505 with the same argument order and the same operations. They are deliberately **not** the FIPS round formulation.

* `first(w) = w.0`.
* `first_add(e, w) = (wadd(e, w.0), w.1, w.2, w.3)`.
* `first_half(h, w) = first_add(rotl(h.0, 30), w)`.
* `msg1(a, b) = xor4(a, (a.2, a.3, b.0, b.1))`.
* `msg2(a, b) = (w16, w17, w18, w19)`, where:
  * `w16 = rotl(a.0 ⊕ b.1, 1)`;
  * `w17 = rotl(a.1 ⊕ b.2, 1)`;
  * `w18 = rotl(a.2 ⊕ b.3, 1)`;
  * `w19 = rotl(a.3 ⊕ w16, 1)`.
* `sched(v0, v1, v2, v3) = msg2(xor4(msg1(v0, v1), v2), v3)`. This is the `schedule!` macro.
* The functions `g`, in the code's own forms:
  * `chC(x, y, z) = z ⊕ (x ∧ (y ⊕ z))`, which is `bool3ary_202`;
  * `parP(x, y, z) = x ⊕ y ⊕ z`, which is `bool3ary_150`;
  * `majM(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`, which is `bool3ary_232`.
* `rnds4(g, (a, b, c, d), (t, u, v, w))` is the following sequential computation. Every `+` is `wadd`.

  ```
  e := 0
  e := e + rotl(a,5) + g(b,c,d) + t;   b := rotl(b,30)
  d := d + rotl(e,5) + g(a,b,c) + u;   a := rotl(a,30)
  c := c + rotl(d,5) + g(e,a,b) + v;   e := rotl(e,30)
  b := b + rotl(c,5) + g(d,e,a) + w;   d := rotl(d,30)
  result (b, c, d, e)
  ```

  Each `+` chain is evaluated left to right as in the source. Because `wadd` is associative and commutative, the grouping is immaterial to the value.
* `rnds4c`, `rnds4p` and `rnds4m` are `rnds4` with `g = chC`, `parP` and `majM`.
* `KV_i = (K_i, K_i, K_i, K_i)`, where:
  * `K_0 = 0x5a827999`;
  * `K_1 = 0x6ed9eba1`;
  * `K_2 = 0x8f1bbcdc`;
  * `K_3 = 0xca62c1d6`.
* `round_x4(abcd, work, i)` is:
  * `rnds4c(abcd, add4(work, KV_0))` for `i = 0`;
  * `rnds4p(abcd, add4(work, KV_1))` for `i = 1`;
  * `rnds4m(abcd, add4(work, KV_2))` for `i = 2`;
  * `rnds4p(abcd, add4(work, KV_3))` for `i = 3`.

  It is undefined (a panic) for any other `i`.
* `compress_code(H, B)`, for `|H| = 5` and `|B| = 64`. The values are defined in this order:
  1. `M_j = B[4j]·2^24 + B[4j+1]·2^16 + B[4j+2]·2^8 + B[4j+3]`, the big-endian word, for `0 ≤ j < 16`.
  2. `v_k = (M_{4k}, M_{4k+1}, M_{4k+2}, M_{4k+3})` for `0 ≤ k < 4`, and `v_k = sched(v_{k−4}, v_{k−3}, v_{k−2}, v_{k−1})` for `4 ≤ k < 20`.
  3. `x_{−1} = (H[0], H[1], H[2], H[3])`.
  4. `x_0 = round_x4(x_{−1}, first_add(H[4], v_0), 0)`.
  5. `x_k = round_x4(x_{k−1}, first_half(x_{k−2}, v_k), ⌊k/5⌋)` for `1 ≤ k < 20`.
  6. With `(a, b, c, d) = x_19` and `e = rotl(first(x_18), 30)`:

     `compress_code(H, B) = [wadd(H[0], a), wadd(H[1], b), wadd(H[2], c), wadd(H[3], d), wadd(H[4], e)]`.

  This recurrence is the release's unrolled sequence (`lib.rs` 449–504). The variables `h0` and `h1` alternate as `x_k` for odd and even `k`, and `w0 … w4` cycle as `v_k`. An unrolled Pearlite transcription is also acceptable if it is the same sequence of calls. The reviewer checks the transcription against the source lines.
* `hashBlocks_code(H, bs)` is the left fold of `compress_code` over the sequence of blocks `bs`.

## FIPS byte-level observables

These transcribe the Lean definitions of the same names in `Sha1Spec` and must agree with them. The reviewer checks the transcription.

* `inDomain(m) ⇔ 8·|m| < 2^64`.
* `pad(m) = m ++ [0x80] ++ zeros(k) ++ be64(8·|m|)`, where `k = (56 + 64 − (|m|+1) mod 64) mod 64`. This `k` is the least `k ≥ 0` with `(|m|+1+k) mod 64 = 56`. `be64` gives the 8 big-endian bytes and is exact under `inDomain(m)`.
* `blocksOf(l)` is the sequence of `⌊|l|/64⌋` complete blocks, where block `i` is `l[64i .. 64i+64]`.
* `digestBytes(H)` gives the 20 bytes `H[0] … H[4]`, each word big-endian.
* `sha1_code(m) = digestBytes(hashBlocks_code(H0, blocksOf(pad m)))`.
* `utf8(cs)` is the UTF-8 encoding (RFC 3629) of a sequence of Unicode scalar values, the view of a `str`. Byte offset `k` is a char boundary of `cs` when `k = |utf8(cs[..j])|` for some `j ≤ |cs|`.

## Representation relation

For a `Sha1` value `s`, the components are as follows:

* `h = s.state.state@`, five `W32`;
* `len = s.len@`;
* `bufLen = s.blocks.len@`;
* `buf = s.blocks.block@`, 64 bytes.

`Rep_code(s, m)` holds when all of the following hold:

* `bufLen < 64`;
* `len mod 64 = 0`;
* `|m| = len + bufLen`;
* `m[len..] = buf[..bufLen]`;
* `h = hashBlocks_code(H0, blocksOf(m[..len]))`.

This is `Sha1Spec.Absorbed` with `compress_code` in place of `compress`. The array type supplies `|buf| = 64`. Buffer bytes at positions `≥ bufLen` are unconstrained. `Rep_code` determines `|m|`, `m[len..]` and the chaining value, but not `m[..len]`.

Write `Wf(s)` for `bufLen < 64 ∧ len mod 64 = 0`. Write `Reachable(s)` for `∃ m. Rep_code(s, m)`.

Rust signatures carry no ghost message argument. The contracts below therefore quantify over the represented message: a precondition `∃ m`, and a postcondition `∀ m`. Since every `m` with `Rep_code(s, m)` has the same length, `inDomain` is a function of `s`. It is `8·(len + bufLen) < 2^64`.

## Contracts

### Helpers and compression

* **CR-HELPERS** Each helper returns its logic function, applied to the lane values of its arguments. There is no precondition. The exception is `sha1_digest_round_x4`, which requires `0 ≤ i ≤ 3`; all its call sites pass literals. The helpers are `sha1_first`, `sha1_first_add`, `sha1_first_half`, `sha1msg1`, `sha1msg2`, `sha1rnds4c`/`p`/`m` and `sha1_digest_round_x4`. `u32x4 + u32x4` is `add4`, and `u32x4 ^ u32x4` is `xor4`.
* **CR-PROCESS** `Sha1State::process(&mut self, block: &[u8; 64])` has no precondition. It ensures `(^self).state@ = compress_code(self.state@, block@)`.
* **CR-AS-BLOCK** `as_block(input)` requires `input@.len() = 64`. It ensures `result@ = input@`.

### Streaming: C-INPUT (`Blocks::input<F: FnMut(&[u8; 64])>`)

The contract is stated by **chaining the closure's `postcondition_mut`**. The idiom is creusot-std's `FnMut` model: `precondition`, `postcondition_mut(self, args, ^self, result)` and `hist_inv`. No ghost history argument is added.

Let `p = self.block@[..self.len@] ++ input@`, `bs = blocksOf(p)` and `n = |bs|`. For closure states `f` and `g` and a sequence of blocks `cs`, define `Chain(f, cs, g)` as follows:

* There are closure states `f_0 = f, f_1, …, f_|cs| = g`.
* For every `j < |cs|`, `f_j.postcondition_mut((b_j,), f_{j+1}, ())` holds, where `b_j` is any `&[u8; 64]` with `b_j@ = cs[j]`.

The contract is:

* `requires self.len@ < 64`.
* `requires ∀ j < n, ∀ g. Chain(f, bs[..j], g) ⇒ g.precondition((b,))` for every `b` with `b@ = bs[j]`. The closure must accept each block from every state reachable by the calls before it.
* `ensures Chain(f, bs, ^f)`.
* `ensures (^self).len@ = |p| mod 64`.
* `ensures (^self).block@[..(^self).len@] = p[64·n ..]`.

It does not panic: the internal `assert_eq!(self.len, 0)` holds on every path.

Chaining specifies the closure's state transformation. The exact call sequence is observable only through the closure's own postcondition. For any closure whose postcondition records its argument, `Chain` implies that `f` is called exactly `n` times, on `bs[0], …, bs[n−1]` in order. The update closure below is such a closure: it records the argument by compressing it. A Creusot proof that uses a ghost history in the annotated copy, instead of chaining, must state an equivalent contract and disclose the choice.

### C-UPDATE-CLOSURE (annotation on the closure in `Sha1::update`)

The closure captures `len: &mut u64` and `state: &mut Sha1State`. Its intended contract is:

* `requires len@ + 64 ≤ 2^64 − 1`;
* `ensures (^len)@ = len@ + 64`;
* `ensures (^state).state@ = compress_code(state.state@, block@)`.

`block.len() as u64` is `64`.

### C-UPDATE, C-UPDATE-SEQ, C-NEW, C-RESET, C-DIGEST

* **C-UPDATE** `Sha1::update(&mut self, data: &[u8])`:
  * `requires Reachable(*self)`;
  * `requires 8·(self.len@ + self.blocks.len@ + data@.len()) < 2^64`;
  * `ensures ∀ m. Rep_code(*self, m) ⇒ Rep_code(^self, m ++ data@)`.
* **C-UPDATE-SEQ** (optional, a corollary) Take slices `x_1 … x_k` with `inDomain(x_1 ++ … ++ x_k)`. Successive updates from `Sha1::new()` give `s` with `Rep_code(s, x_1 ++ … ++ x_k)`. The result is independent of how the message is split.
* **C-NEW** `Sha1::new()` ensures `Rep_code(result, [])`.
* **C-RESET** `Sha1::reset(&mut self)` has no precondition. It ensures `Rep_code(^self, [])`. Buffer bytes are not constrained by the contract; the release keeps them.
* **C-DIGEST** `Sha1::digest(&self)`:
  * `requires Reachable(*self)`;
  * `requires 8·(self.len@ + self.blocks.len@) < 2^64`;
  * `ensures ∀ m. Rep_code(*self, m) ⇒ result.data.state@ = hashBlocks_code(H0, blocksOf(pad m))`.

  Together with `Digest::bytes` (`bytes(d)@ = digestBytes(d.data.state@)`, called **CR-BYTES**), the digest bytes are `sha1_code(m)`. `&self` is not mutated. The function does not panic. This covers both finalization branches (`blocks.len < 56`: one final block; `≥ 56`: two), the `as_block` calls on `last[0..64]` and `last[64..128]`, and the checked `(len + blocks.len) * 8`.

### C-FROM-SLICE and C-FROM-STR (`Sha1::from<D: AsRef<[u8]>>`)

* **C-FROM-SLICE** `D = &[u8]`. `as_ref` resolves through `impl AsRef<U> for &T` and `impl AsRef<[T]> for [T]`, which is the identity on the slice. If `inDomain(data@)`, then `Rep_code(result, data@)`.
* **C-FROM-STR** `D = &str`. `as_ref` resolves through `impl AsRef<U> for &T` and `impl AsRef<[u8]> for str`, which is `str::as_bytes`. If `inDomain(utf8(s@))`, then `Rep_code(result, utf8(s@))`.
* The generic body calls `data.as_ref()` on an abstract `D`. Covering both instances needs one of two approaches:
  * **(a)** A ledgered standard-library model that gives `AsRef<[u8]>::as_ref` a logical result for the two instances. The generic contract is then: if `as_ref` returns `x` and `inDomain(x@)`, then `Rep_code(result, x@)`.
  * **(b)** Two disclosed monomorphic instantiations. These do not cover other `D`.

  Approach (a) is preferred. Under either approach, other `AsRef` implementors are out of scope.

### FromStr for Digest

* **Intended contract.** The intended contract is C-PARSE-TOTAL, C-PARSE-OK, C-PARSE-ERR and C-PARSE-ROUNDTRIP, exactly as in the Aeneas specification. In summary:
  * `from_str` returns for every `&str` and never panics.
  * It returns `Ok(d)` exactly when the input is 40 ASCII hex digits, case-insensitive. Word `i` of `d` is then the big-endian value of digits `8i … 8i+7`.
  * Otherwise it returns `Err`.

  **This contract is known to be false for the release.** Finding SHA1-002: a 40-byte input whose group boundary splits a multi-byte character panics. Finding SHA1-003: a leading `+` in a group is accepted. A Creusot proof cannot establish this contract on the release code. It remains the intended contract, and the discrepancy is reported against it.
* **Model of `u32::from_str_radix(t, 16)`.** Let `b = utf8(t@)`. The model gives the following results:
  * If `|b| = 0`, the result is `Err`.
  * If `|b| = 1` and `b[0] ∈ {'+', '-'}`, the result is `Err`.
  * Otherwise, let `ds = b[1..]` if `b[0] = '+'`, else `ds = b`. A leading `-` is not stripped for unsigned types, and is then an invalid digit.
  * If every byte of `ds` is an ASCII hex digit (`0–9`, `a–f`, `A–F`), let `v` be the big-endian base-16 value of `ds`. The result is `Ok(v)` if `v < 2^32` and `Err` otherwise.
  * Otherwise the result is `Err`.

  Error kinds are not observed, because `from_str` maps every error to `DigestParseError`. On an 8-byte group the result is `Ok` exactly when the group is 8 hex digits, or `+` followed by 7 hex digits. Overflow cannot occur. A native probe with rustc 1.100.0 matched this model for `""`, `"+"`, `"-"`, `"-0000000"`, `"+-000000"`, `"++000000"`, `"+0000000"`, `"+FFFFFFF"`, `"FFFFFFFF"`, `"fFfFfFfF"`, `"0000000g"` and `" 0000000"`.
* **C-PARSE-RELEASE (the release-behaviour target).** The input is an ASCII-only `&str` `s` with byte length 40, which is also its character count. Let `g_i = s[8i .. 8i+8]` for `i = 0 … 4`. Then:
  * `from_str(s) = Ok(d)` exactly when every `g_i` is accepted by the model above. Word `i` of `d` is then that group's value.
  * Otherwise `from_str(s) = Err(_)`.
  * The function does not panic.

  Every ASCII offset is a char boundary, so the slicing is safe. For ASCII input with byte length other than 40, the result is `Err`.
* **C-PARSE-RELEASE-GENERAL (optional, any `&str`).** Let `b = utf8(s@)`.
  * If `|b| ≠ 40`, the result is `Err`.
  * Otherwise, process `idx = 0, 1, 2, 3, 4` in order. If offset `8·idx + 8` is not a char boundary, the function panics. Offset `8·idx` was already checked in the previous step, and offsets 0 and 40 are boundaries. Otherwise, if the group is rejected by the model, the result is `Err`, and later groups are not examined. If all five groups are accepted, the result is `Ok` as above.

  A Creusot contract for this case states the non-panic condition as a precondition. Let `k` be the least `idx` whose offset `8·idx + 8` is not a char boundary, if there is one. The function does not panic exactly when there is no such `k`, or some group `j < k` is rejected by the model. The postcondition is then the `Ok`/`Err` result above. The panic case itself is evidenced natively (SHA1-002), not formally.

## Standard-library models

These are the standard-library items the annotated copy may need. Each needs either creusot-std's own contract or an extern specification with the stated semantics, recorded in a ledger of trusted models. Application code is never trusted.

| Item | Used in | Assumed semantics | Not guaranteed |
| --- | --- | --- | --- |
| `u32::wrapping_add` | Helpers, `process` | `wadd` | — |
| `u32::rotate_left(n)` | Helpers | `rotl(x, n)` for `0 < n < 32` (only 1, 5 and 30 are used) | Other `n` |
| `^`, `&` and `|` on `u32`; `<<` and `>>` on `u32`/`u64` with amount `<` width | `process`, `digest`, `bytes` | Bitwise operations; shifts with the checked amount precondition | — |
| `as` casts `u8→u32`, `u64→u8`, `u32→u8`, `u32→u64`, `u32→usize`, `usize→u32`, `usize→u64` | Throughout | Zero-extension or truncation modulo `2^w` | — |
| Checked `+`, `+=` and `*` on `u64`/`u32`/`usize` | `update` closure, `digest`, `input` | Mathematical result, with the precondition that it fits | — |
| `core::cmp::min::<usize>` | `input` | Minimum | — |
| `<[u8]>::len`; `<[u8; N]>::len` / `self.block.len()` | `input`, closure | Sequence length, `N` | — |
| `Index`/`IndexMut` with `Range`, `RangeTo` and `RangeFrom` on `[u8; N]` and `[u8]`; scalar index on `[u8; 128]`, `[u32; 5]`, `[u8; 64]` | `input`, `digest`, `process`, `from_str` | Subsequence views; `IndexMut` writes back in place. Requires `a ≤ b ≤ len` for ranges and `i < len` for scalars, otherwise a panic. | — |
| `<[u8]>::clone_from_slice` (or `copy_from_slice`, A3) | `input`, `digest` | Destination becomes the source. Requires equal lengths. | Non-`Copy` element types |
| `<[u8]>::chunks(64)` and `Chunks::next` (only if A2 keeps the iterator) | `input` | Yields `input[64k .. min(64k+64, len)]` in order. Chunk size is non-zero. | Other chunk sizes |
| `<&[u8; 64]>::try_from(&[u8])` and `Result::unwrap` (A1) | `as_block` | `Ok` with identical elements exactly when the length is 64 | — |
| `<[u32; 16]>::iter_mut().enumerate()` | `process` | Visits indices `0 … 15` in order with mutable access to each element; the final array holds the written values | — |
| `AsRef<[u8]>`: the blanket `&T` impl, `[T]` (identity), `str` (`as_bytes`) | `from` | Identity, or `utf8(s@)` | Other implementors |
| `str::as_bytes`, `str::len` | `from` (`&str`), `from_str` | `utf8(s@)` and its length | — |
| `Index<Range<usize>>` for `str` | `from_str` | Requires both ends to be char boundaries and `≤ len`, otherwise a panic. The result is the `str` whose `utf8` is `b[a..b]`. | — |
| `u32::from_str_radix(_, 16)` | `from_str` | The model above | Radixes other than 16; error kinds |
| `Result::map_err`, `?` / `try!` | `from_str` | Standard | — |
| Derived `Default`/`Clone`/`Copy` for `Sha1State`/`Digest`; `[0u8; N]` and `[0u32; N]` initialisers | `new`, `digest`, `from_str` | All zero, or a bitwise copy | — |

The closure traits (`FnMut`, `precondition`, `postcondition_mut` and `hist_inv`) are creusot-std's own model and are part of the verifier's trusted base. They are not added assumptions.

## Cross-tool composition

The Creusot results are stated relative to `compress_code`, a transcription of the release round code. The FIPS meaning of the compression comes from the Lean side. There, `process_correct` (Aeneas profile) proves that the Aeneas-extracted, adapted body of `Sha1State::process` computes `Sha1Spec.compress`, the FIPS 180-4 compression. The conclusion "`Sha1::digest` returns FIPS SHA-1" combines three steps:

1. Creusot shows that `digest`, `update` and `from` compute `hashBlocks_code` over `pad m` (C-DIGEST, C-UPDATE).
2. A reviewer checks that `compress_code` is a faithful transcription of the same source lines that Aeneas extracts. The `as_block` and `Blocks::input` adaptations do not affect `process`.
3. Lean shows that those lines compute `compress`.

This combination is an **informal cross-tool argument, not a single checked theorem**. Its correctness depends on two unchecked correspondences:

* the Pearlite `compress_code` with the Rust source;
* the Pearlite byte-level observables with their Lean namesakes.

It also depends on the Aeneas adaptation disclosures. Reports must present the two tools' results and this argument separately, and must not claim end-to-end machine-checked FIPS conformance from their combination. A Creusot proof that additionally proves `compress_code = FIPS compression` in Pearlite would remove the first correspondence. That is not required.

## Exclusions and not-in-scope

* Derived `PartialEq`/`Ord`/`Hash` for `Sha1` and `Digest`. They are covered on the Aeneas side; Creusot would need a `DeepModel`.
* `Display`/`Debug` and `hexdigest` (`Formatter`).
* `serde`.
* `std::error::Error`.
* Messages outside `inDomain`.
* `AsRef` implementors other than `&[u8]` and `&str`.

## Open questions

* **Q-C1.** Does creusot-std 0.14 provide contracts for `u32::rotate_left`, `iter_mut().enumerate()` on arrays and `cmp::min`? If it does not, they join the ledger above. This must be checked by probe, not assumed.
* **Q-C2.** In C-INPUT, the closure argument is `&self.block` for the first, buffered block. The closure therefore borrows a field of the `Blocks` being mutated, while `f` is a separate value. The chaining contract treats the argument by value (`b@`). The proof must not need aliasing facts beyond that.
* **Q-C3.** If A2 is realised as an index loop, the loop must reproduce the release's chunk sequence. Every chunk except possibly the last has length 64 and is passed to `f`. A shorter final chunk is copied into the buffer and sets `self.len`. An empty `input` yields no chunks, which leaves `self.len = 0`. The reviewer should confirm this equivalence explicitly in the correspondence record.

## Specification changes

* **2026-12-15.** Initial version (specification role, round 2).
