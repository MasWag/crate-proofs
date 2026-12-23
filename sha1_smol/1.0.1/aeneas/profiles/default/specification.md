# sha1_smol 1.0.1 functional contracts

These contracts were written independently of any proof (none existed when they were written). They come from FIPS PUB 180-4 (Secure Hash Standard, August 2015) §§3.2, 4.1.1, 4.2.1, 5.1.1, 5.2.1, 5.3.1, 6.1.1 and 6.1.2, the rustdoc comments of the release source and the public API. The mathematical observables are defined in core Lean in [proofs/Sha1Spec.lean](proofs/Sha1Spec.lean) (module and namespace `Sha1Spec`). That file follows the standard one round at a time. It deliberately does not follow the crate's four-round, SIMD-emulating structure. The specification is fixed independently of whether the implementation satisfies it. Where the docs are silent, an item is marked **inferred**. Where a native probe of the release source disagrees with an intended contract, the disagreement is listed under open questions, and the contract is not weakened.

## Scope and build selection

* Source: the unchanged crates.io archive of `sha1_smol` 1.0.1, identified by [source.lock.json](../../../source.lock.json) and restored to `.work/source`. Files: `src/lib.rs`, `src/simd.rs`.
* Target: `aarch64-apple-darwin`. `usize` is 64 bits wide.
* Extraction selection: **no default features** (the crate has no default features). Feature surface:

| Feature | Adds | Notes |
| --- | --- | --- |
| (none) | `DIGEST_LENGTH`; `Sha1` with `new`, `from`, `reset`, `update`, `digest`; `Default`, derived `Clone`/`PartialEq`/`Eq`/`PartialOrd`/`Ord`/`Hash` for `Sha1`; `Digest::bytes`; derived `PartialEq`/`Eq`/`PartialOrd`/`Ord`/`Hash`/`Clone`/`Copy`/`Default`, `FromStr`, `Display`, `Debug` for `Digest`; `DigestParseError` with derived `Copy`/`Clone`/`Hash`/`Eq`/`PartialEq`/`Ord`/`PartialOrd`/`Debug` and `Display` | The verification scope |
| `alloc` | `Sha1::hexdigest` | See open question Q1: the crate does not build with `alloc` alone |
| `std` (implies `alloc`) | `impl std::error::Error for DigestParseError` (`description`); makes `hexdigest` build | Excluded (see below) |
| `serde` | `Serialize`/`Deserialize` for `Digest` | Excluded (see below) |

## Mathematical observables (Lean names in `Sha1Spec`)

`Byte := BitVec 8` and `Word := BitVec 32`. A Rust `u8`/`u32` value `x` is observed as `x.bv`. A Rust `u64`/`u32` counter is observed as `x.val : Nat`.

| Lean definition | Signature | FIPS 180-4 |
| --- | --- | --- |
| `ROTL` | `Nat → Word → Word` | §3.2, `(x <<< n) ||| (x >>> (32 - n))` |
| `Ch`, `Parity`, `Maj`, `f` | `Word → Word → Word → Word`; `f : Nat → Word → Word → Word → Word` | §4.1.1 |
| `K` | `Nat → Word` | §4.2.1 |
| `HashValue` (fields `h0 … h4 : Word`), `HashValue.toList` | structure; `HashValue → List Word` | `H_0 … H_4` |
| `H0` | `HashValue` | §5.3.1 |
| `blockWords`, `extendSchedule`, `schedule` | `List Byte → List Word`; `Nat → List Word → List Word`; `List Byte → List Word` | §5.2.1, §6.1.2 step 1 (big-endian words; `W_0 … W_79`) |
| `Vars`, `round`, `rounds` | `Nat → Word → Vars → Vars`; `List Word → Vars → Vars` | §6.1.2 steps 2–3 |
| `compress` | `HashValue → List Byte → HashValue` | §6.1.2 steps 1–4, including the five final additions modulo 2^32 |
| `inDomain` | `List Byte → Prop` (decidable), `8 * m.length < 2^64` | §5.1.1 domain |
| `padZeroCount`, `pad` | `Nat → Nat`; `List Byte → List Byte` | §5.1.1, byte-aligned: `m ++ [0x80] ++ zeros k ++ be64(8·|m|)` with the least `k ≥ 0` such that `(|m|+1+k) % 64 = 56` (`padZeroCount_spec`, `padZeroCount_minimal`) |
| `blocksOf` | `List Byte → List (List Byte)` | §5.2.1, complete 64-byte blocks in order |
| `hashBlocks` | `HashValue → List (List Byte) → HashValue` | §6.1.2, the iteration |
| `digestBytes` | `HashValue → List Byte` | §6.1.2, the 160-bit output, each word big-endian (20 bytes) |
| `sha1`, `sha1Words` | `List Byte → List Byte`; `List Byte → HashValue` | The full hash and the final hash value |
| `Absorbed` | `List Word → Nat → Nat → List Byte → List Byte → Prop` | Streaming observation (below) |
| `parseDigestHex?`, `renderDigestHex` | `List Char → Option HashValue`; `HashValue → List Char` | Hex text of a digest (below) |

The kernel checks the following vectors with `decide +kernel` (no `native_decide`). Every check depends only on `propext`, `Classical.choice` and `Quot.sound`. The FIPS/NIST examples are `""` ↦ `da39a3ee…afd80709`, `"abc"` ↦ `a9993e36…9cd0d89d` and the two-block 56-byte `"abcdbcdecdef…nopq"` ↦ `84983e44…e54670f1`. The crate's documented `"Hello World!"` ↦ `2ef7bde6…1c232871` is also checked, along with a hex round trip and `Absorbed` for the fresh state.

### Streaming observation

For a Rust `s : Sha1`, write `Rep(s, m)` for

`Absorbed (s.state.state.map (·.bv)) s.len.val s.blocks.len.val (s.blocks.block.map (·.bv)) m`.

`Absorbed h len bufLen buf m` holds exactly when all of the following hold:

* `buf.length = 64`.
* `bufLen < 64`.
* `len % 64 = 0`.
* `m.length = len + bufLen`.
* `m.drop len = buf.take bufLen`.
* `h = (hashBlocks H0 (blocksOf (m.take len))).toList`.

So `len` is 64 times the number of compressed blocks, and the hasher has absorbed the compressed blocks followed by the first `bufLen` buffer bytes. Buffer bytes at positions `≥ bufLen` are unconstrained (stale). `Rep(s, m)` determines `|m|`, the buffered tail `m.drop len` and the chaining value of the processed prefix `m.take len`, but not that prefix itself, because `hashBlocks H0` is not injective. It also does not determine `s`.

## Representation and size premises

* `usize` = `u64`. Borrowed slices have Rust-representable lengths. A `&str` is valid UTF-8.
* FIPS domain: `inDomain m ⇔ 8·|m| < 2^64 ⇔ |m| < 2^61`. Within the domain, the following hold:
  * The `u64` field `len` never exceeds `|m|`, so `*len += 64` cannot overflow.
  * `Blocks.len : u32` stays `< 64`, so `self.len += amt as u32` cannot overflow.
  * The `as u32`, `as u64` and `as usize` casts of values `< 64` and `< 2^61` are lossless.
  * In `digest`, `(len + blocks.len) * 8` is exactly `8·|m| < 2^64`.

  The bound is tight for `digest`. Aeneas models `+` and `*` on `u64` as checked operations, so outside the domain that product fails. Rust panics in debug builds and wraps in release builds. No contract covers messages outside the domain.
* Every contract below is a total-success statement `∃ out, f input = ok out ∧ P out` over the Aeneas-generated function, with the premises listed. A function taking `&self` must have no observable effect on `self`. If extraction produces a backward function for such an argument, it must be the identity.

## Public API contracts

The IDs are used in the coverage ledger. Unless marked inferred, each contract follows from the docs plus FIPS 180-4.

* **C-LEN** `DIGEST_LENGTH = 20`, which is `(digestBytes H).length` for every `H` ("The length of a SHA1 digest in bytes").
* **C-NEW** `∃ s, Sha1::new() = ok s ∧ Rep(s, [])` ("Creates an fresh sha1 hash object").
* **C-DEFAULT** `<Sha1 as Default>::default()` returns the same value as `Sha1::new()`, and therefore satisfies `Rep(·, [])` (documented equivalence).
* **C-UPDATE** For all `s`, `m` and `data : &[u8]` (as `x`): if `Rep(s, m)` and `inDomain (m ++ x)`, then `∃ s', update(s, data) = ok s' ∧ Rep(s', m ++ x)`. The output `s'` is the final value of `*self`.
* **C-UPDATE-SEQ** (corollary of C-NEW and C-UPDATE, to be stated as its own theorem): take any finite sequence of slices `x₁ … xₙ` (including empty slices and `n = 0`) with `inDomain (x₁ ++ … ++ xₙ)`. Updating a fresh hasher with them in order yields `s` with `Rep(s, x₁ ++ … ++ xₙ)`. Combined with C-DIGEST, the digest is `sha1 (x₁ ++ … ++ xₙ)`, independent of how the message is split into calls ("The sha1 object can be updated multiple times").
* **C-DIGEST** For all `s` and `m`: if `Rep(s, m)` and `inDomain m`, then `∃ d, digest(s) = ok d`, where the following hold:
  * `d.data.state.map (·.bv) = (sha1Words m).toList`.
  * Equivalently, by C-BYTES, `bytes(d)` observes `sha1 m`.

  `s` is unchanged, so `digest` may be called again or followed by more updates.
* **C-RESET** For every raw `s : Sha1` (no premise; `Rep` is not required beforehand), `∃ s', reset(s) = ok s' ∧ Rep(s', [])`. The contract places no requirement on the buffer bytes. Note: `reset` does not clear `blocks.block`, so the stale bytes of `s` remain in `s'` (allowed by `Absorbed`).
* **C-FROM** `Sha1::from<D: AsRef<[u8]>>(data)`: if the concrete `AsRef<[u8]>` implementation returns `ok x` on `data` and `inDomain x`, then `∃ s, from(data) = ok s ∧ Rep(s, x)`. The documented definition is "making a new Sha1 object and calling update on it once". Generic dispatch needs a contract for each concrete implementation. The required instances are `&[u8]` and `&str` (the latter via `str::as_bytes`, the documented "hash from a utf-8 string"). Other instances need their own `AsRef` contract.
* **C-CLONE-SHA1** For every `s`, `∃ s', clone(s) = ok s' ∧ s' = s` (all fields, including stale buffer bytes). Hence `Rep(s, m) → Rep(s', m)`.
* **C-BYTES** For every `d : Digest` (no premise; all five words are reachable through `FromStr`), `∃ a, bytes(d) = ok a ∧ a.map (·.bv) = digestBytes H` where `H` is the five words of `d`. That is, the bytes are the words in big-endian order, most significant byte first ("the 160 bit (20 byte) digest as a byte array").

### Digest derived traits (structural; field `data: Sha1State { state: [u32; 5] }`)

Write `w(d)` for the list of the five words of `d`, in index order.

* **C-DEQ** `eq(d₁, d₂) = ok (w(d₁) = w(d₂))`, and `ne` is its negation.
* **C-DORD** `cmp(d₁, d₂)` is the lexicographic comparison of `w(d₁)` and `w(d₂)` as unsigned integers (derived `Ord` on `[u32; 5]`). `partial_cmp = Some ∘ cmp`, and `lt`/`le`/`gt`/`ge` agree with it. This coincides with the lexicographic order on `bytes()`, because each word is encoded with a fixed width, most significant byte first. That fact is a property of the observables (stated here so a consumer may rely on it once proved). It is not a separate implementation obligation.
* **C-DDEFAULT** `Digest::default()` has `w = [0, 0, 0, 0, 0]`, so `bytes()` is twenty zero bytes. This is not the digest of any message under test.
* **C-DCOPY** `clone(d) = ok d`. `Copy` is a bitwise copy.

### FromStr for Digest

The docs say only that "a digest can be parsed from a hex string" (`Digest` rustdoc), and that `to_string` gives the hex string. The intended contract below separates documented and inferred parts. Let `cs` be the Unicode scalar sequence of `s` (for ASCII input this is the same as its bytes).

* **C-PARSE-TOTAL** (**inferred**: idiomatic `FromStr` reports malformed input with `Err` rather than panicking) For every `s : &str` of any length and content, `∃ r, from_str(s) = ok r`.
* **C-PARSE-OK** `r = Ok d` exactly when `parseDigestHex? cs = some H`, and then the words of `d` are `H`. `parseDigestHex?` accepts exactly the strings of 40 ASCII hex digits, and word `i` is the big-endian value of digits `8i … 8i+7`. The parts of this contract have different status:
  * Acceptance of the 40 lower-case digits produced by `Display` is **documented**, by the docs and the `test_parse` and serde round-trip examples.
  * Acceptance of upper-case `A–F` is an **inferred decision**. The docs are silent. Hexadecimal is conventionally case-insensitive, and `Display` emits lower case.
  * Rejection of everything else is **inferred**. This covers wrong length (measured in bytes or characters; any accepted string is ASCII), signs, whitespace, prefixes such as `0x`, and non-ASCII characters.
* **C-PARSE-ERR** Otherwise `r = Err e`. `DigestParseError` carries no payload, so all errors are equal.
* **C-PARSE-ROUNDTRIP** (**documented by example**) For every `H`, `parseDigestHex? (renderDigestHex H) = some H`. `renderDigestHex` is the 40-digit lower-case big-endian rendering (the format `Display` is observed to produce; `Display` itself is not modelled).

### DigestParseError

The type has a single value, `DigestParseError(())` (with a private field). It has the following properties:

* `eq` always returns `ok true`.
* `cmp` always returns `ok Equal`.
* `clone` is the identity.

`Display`, `Debug`, `Hash` and `std::error::Error` are excluded.

### Sha1 derived PartialEq / Eq / PartialOrd / Ord (docs silent)

* **L-SHA1-LAWS** (documented by the `core::cmp` trait contracts) `eq` is an equivalence relation. `cmp` is a total order consistent with `eq`, and `partial_cmp = Some ∘ cmp`.
* **E-SHA1-OBS** (**inferred expectation, undocumented**) Two hashers that have absorbed the same message compare equal: `Rep(s₁, m) ∧ Rep(s₂, m) → eq(s₁, s₂) = ok true`.
* **E-SHA1-RESET** (**inferred expectation, undocumented**) A reset hasher equals a fresh one: `eq(reset(s), new()) = ok true`.
* **E-SHA1-CLONE** `eq(clone(s), s) = ok true`. This follows from C-CLONE-SHA1 and L-SHA1-LAWS.

The two expectations are stated so that a proof or a refutation can address them. This specification does not assert that the implementation meets them (see Q3). `Ord` on hashers has no documented meaning beyond L-SHA1-LAWS.

## Internal helper obligations (private items; not API claims)

These are helper contracts for private code. Proving them does not establish any public contract by itself, and they do not count as API coverage. Write `ROTL`, `+` and `⊕` as in `Sha1Spec`, all modulo 2^32. A `u32x4(x0, x1, x2, x3)` is the four-tuple of its lanes.

* `simd::u32x4`:
  * `Add` / `Sub` are lane-wise `wrapping_add` / `wrapping_sub`.
  * `BitAnd` / `BitOr` / `BitXor` are lane-wise.
  * `Shl` / `Shr` by `usize` or by `u32x4` are lane-wise shifts. They are total exactly when every shift amount is `< 32`, because Rust's checked shift fails otherwise.
* `simd::u64x2::Add` is lane-wise `wrapping_add`.
* Of the `simd` items, only `u32x4` with `Add` and `BitXor` is used by `lib.rs`. The rest is dead code, and a proof only needs it if it is extracted.
* `sha1_first(w) = w.0`. `sha1_first_add(e, w) = (e + w.0, w.1, w.2, w.3)`. `sha1_first_half(h, w) = sha1_first_add(ROTL 30 h.0, w)`.
* `sha1msg1(a, b) = a ⊕ (a.2, a.3, b.0, b.1)`.
* `sha1msg2(a, b) = (w16, w17, w18, w19)`, where:
  * `w16 = ROTL 1 (a.0 ⊕ b.1)`;
  * `w17 = ROTL 1 (a.1 ⊕ b.2)`;
  * `w18 = ROTL 1 (a.2 ⊕ b.3)`;
  * `w19 = ROTL 1 (a.3 ⊕ w16)`.
* Schedule step: let `v_k = (W_{4k}, W_{4k+1}, W_{4k+2}, W_{4k+3})` with `W = schedule block`. For `4 ≤ k < 20`, `sha1msg2(sha1msg1(v_{k-4}, v_{k-3}) ⊕ v_{k-2}, v_{k-1}) = v_k`.
* `sha1rnds4c` / `sha1rnds4p` / `sha1rnds4m` with `g = Ch` / `Parity` / `Maj`:

  `sha1rnds4X((a,b,c,d), (q0,q1,q2,q3))` equals `(a',b',c',d')`. Here `(a',b',c',d',_)` comes from applying four FIPS rounds to `Vars (a,b,c,d,e:=0)` in order. Each round is `round` with `f_t` replaced by `g`, and with the summand `K_t + W_t` replaced by `q0`, `q1`, `q2` and `q3` respectively.
* `sha1_digest_round_x4(abcd, work, i)`:
  * For `i ∈ {0, 1, 2, 3}` it equals `sha1rnds4{c,p,m,p}(abcd, work + (K_{20i}, K_{20i}, K_{20i}, K_{20i}))`.
  * For any other `i` it fails (panic). It is called only with literals `0 … 3`.
  * In FIPS terms, take a group start `t = 4j` (`0 ≤ j < 20`) and `i = t / 20`, with working variables `v` before round `t`. Then `sha1_digest_round_x4((v.a,v.b,v.c,v.d), (W_t + v.e, W_{t+1}, W_{t+2}, W_{t+3}), i)` equals the `(a,b,c,d)` of `v` after rounds `t … t+3`. The `e` after those rounds is `ROTL 30 v.a`.
* `Sha1State::process(&mut self, block: &[u8; 64])` is total for every state and every block. The new state is `compress H block` (`.toList` observed), where `H` is the old state. **This is the core algorithm obligation.**
* `as_block(input)`: if `input.len() = 64`, it returns a 64-byte array with the same elements. Otherwise it fails (`assert!`).
* `Blocks::input(&mut self, data, f)`: premise `self.len < 64`. Let `p = block.take len ++ data`. Then:
  * `f` is invoked exactly on `blocksOf p`, in order.
  * Afterwards `self.len = |p| % 64` and `block.take self.len = p.drop (64·(|p|/64))`.
* The final-block construction inside `Sha1::digest`: let `bl = blocks.len < 64`. Then `pad m = m.take len ++ L`, where `L` is `last[0..64]` when `bl < 56` and `last[0..128]` otherwise.
* Private `Blocks` impls:
  * `Clone` is a field-wise copy.
  * `PartialEq` compares `(len, all 64 bytes)`.
  * `Ord` is the lexicographic comparison of `(len, block[..])`.

## Exclusions

| Item | Reason |
| --- | --- |
| `Display`/`Debug` for `Digest`, `Display`/`Debug` for `DigestParseError`, `Sha1::hexdigest` | Their output goes through `core::fmt::Formatter`/`write!`, which is not modelled. `hexdigest` also needs `alloc::string::String` and the `std`/`alloc` features (Q1). The intended text is `renderDigestHex`; no claim is made about these items. |
| `Hash` for `Sha1`, `Digest` and `DigestParseError`; `Hash` for `Blocks` | Generic over a caller-supplied `Hasher`, which has no contract. Consistency of `Hash` with `Eq` is not claimed. |
| `serde::Serialize`/`Deserialize` for `Digest` | Optional feature with a generic serializer/deserializer. The intended contract is the hex text of C-PARSE-OK and `renderDigestHex`, but the serde traits are not modelled. |
| `std::error::Error for DigestParseError` (`description`, `std` feature) | `std` feature. The method is deprecated in `std`. It is a constant string, `"not a valid sha1 hash"`, recorded here but not claimed. |
| Messages with `8·|m| ≥ 2^64` | Outside the FIPS 180-4 domain. No contract applies. |

## Trusted models

The proofs will rely on the Aeneas/Charon translation of the release source and on the Aeneas standard-library models. These are trusted, not proved:

* `u32::wrapping_add`, `u32::wrapping_sub` and `u64::wrapping_add` (modulo 2^n).
* `u32::rotate_left`. A bridge lemma to `Sha1Spec.ROTL` is a proof obligation, not an assumption.
* `<<` and `>>` on `u32`/`u64`, including Rust's overflow check for amounts `≥` the bit width.
* `as` casts between `u8`, `u32`, `u64` and `usize`, which truncate or zero-extend.
* `^`, `&`, `|` and `!`.
* Checked `+` and `*` on `u64`/`u32`/`usize`.
* Array and slice indexing, range slicing (`[a..b]`, `[..n]`, `[n..]`) and `clone_from_slice`, including its length-equality panic.
* `slice::chunks` and its iterator.
* `cmp::min`.
* `Iterator::enumerate` over `iter_mut`.
* `u32::from_str_radix`.
* `str::len` and `str` byte-range slicing, including the char-boundary panic.
* Derived `PartialEq`/`Ord` on arrays and tuples.
* The unsafe pointer cast in `as_block`, if Charon translates it.

The observations listed above must match the Rust operations as used in the source. Any model the extraction cannot supply is a blocker, not an axiom.

## Coverage ledger

No proofs exist yet, so every row is open. The core algorithm row comes first.

| Item | Contract | Status |
| --- | --- | --- |
| `Sha1State::process` (private, core) | `compress`, the helper obligation above | open |
| `sha1msg1`, `sha1msg2`, `sha1rnds4c/p/m`, `sha1_digest_round_x4`, `sha1_first*`, `u32x4` `Add`/`BitXor` | Helper obligations | open |
| `Blocks::input`, `as_block` | Helper obligations | open |
| `Sha1::new`, `Default` | C-NEW, C-DEFAULT | open |
| `Sha1::update` | C-UPDATE, C-UPDATE-SEQ | open |
| `Sha1::digest` | C-DIGEST | open |
| `Sha1::reset` | C-RESET | open |
| `Sha1::from` (`&[u8]`, `&str`) | C-FROM | open |
| `Clone for Sha1` | C-CLONE-SHA1 | open |
| `PartialEq`/`Ord` for `Sha1` | L-SHA1-LAWS; E-SHA1-OBS, E-SHA1-RESET (expectations) | open |
| `Digest::bytes`, `DIGEST_LENGTH` | C-BYTES, C-LEN | open |
| `Digest` derived `PartialEq`/`Ord`/`Default`/`Clone`/`Copy` | C-DEQ, C-DORD, C-DDEFAULT, C-DCOPY | open |
| `FromStr for Digest` | C-PARSE-TOTAL, C-PARSE-OK, C-PARSE-ERR, C-PARSE-ROUNDTRIP | open |
| `DigestParseError` derived traits | Single-value structural contracts | open |
| Formatting, `Hash`, serde, `std::error::Error` | Excluded | n/a |

## Known open questions for the prover/reviewer

* **Q1 (feature build).**
  * `hexdigest` is gated on `alloc`, but its body names `std::string::String`/`std::string::ToString`, and `extern crate std` exists only under `std`.
  * A native build of the release source with `--features alloc` (rustc 1.100.0, made in a scratch copy, not in the repository) fails with E0433. So `alloc` alone is not a working build surface.
  * The crate docs disagree with each other. The crate-level docs say `hexdigest` requires `std`, while the method docs say `alloc`.
  * This does not affect the no-default-features extraction.
* **Q2 (FromStr edge cases).** The release code checks only the byte length 40, then calls `u32::from_str_radix(&s[8i..8i+8], 16)` on each group. A native probe (same scratch build) observed two problems:
  * A 40-byte string with a multi-byte character straddling a group boundary (for example `"aaaaaaaé…"`) **panics** with "byte index is not a char boundary". This contradicts C-PARSE-TOTAL.
  * `from_str_radix` accepts a leading `+`. For example, `"+ef7bde6+8ce5404+97d5f04+f95f89f+c232871"` parses to `Ok`, which contradicts the 40-hex-digit reading of C-PARSE-OK.

  Upper-case digits are accepted, matching the inferred decision. The reviewer should decide whether the intended contract stands, so that these become reported deviations. The alternative is to treat the docs as too vague and record the release behaviour separately. This specification keeps the intended contract.
* **Q3 (Sha1 equality).** Derived `PartialEq` on `Sha1` compares all 64 buffer bytes (custom `Blocks::eq`), including stale ones. A native probe showed that `{ new(); update(b"a"); reset() } == new()` is **false**. This contradicts E-SHA1-RESET and hence E-SHA1-OBS. These expectations were inferred, not documented.
* **Q4 (extraction risks, not proof design).** Some constructs may be hard to extract:
  * `as_block` uses an unsafe raw-pointer cast.
  * `Blocks::input` takes a generic `FnMut` closure that captures two `&mut` fields of `Sha1`.
  * `digest` uses `clone_from_slice` on sub-ranges of a 128-byte local.

  The core `process` should be probed early. An extraction blocker for these is not evidence against the contracts.
* **Q5.** `C-FROM` requires a contract for each concrete `AsRef<[u8]>` implementation. Only `&[u8]` and `&str` are required here. Others, such as `String`, `Vec<u8>` and `[u8; N]`, are out of scope unless selected.
* **Q6.** `sha1` in `Sha1Spec` is total. Outside `inDomain` its length field is reduced modulo 2^64. No contract uses it there.

## Round 2 additions (2026-12-15)

These contracts add to the earlier ones and do not change them. The Lean helper definitions are in [proofs/Sha1SpecOrd.lean](proofs/Sha1SpecOrd.lean). It is self-contained core Lean in namespace `Sha1Spec`, with values observed as naturals: `u8`/`u32`/`u64` map to `.val`, equivalently `.bv.toNat`, and Rust's integer order is the order on those naturals. It defines:

* `lexCmpNat : List Nat → List Nat → Ordering`, the slice order: elementwise from the front, the first difference decides, and a proper prefix is less.
* `thenCmp : Ordering → Ordering → Ordering`.
* `blocksCmp`.
* `Sha1Fields` with fields `state`, `bufLen`, `block` and `len`.
* `sha1Cmp : Sha1Fields → Sha1Fields → Ordering`.
* `sha1Key`.
* `digestCmp`.
* `partialOfCmp`.

### C-SHA1-ORD (derived `Ord`/`PartialOrd` for `Sha1`)

For every pair of raw hashers `s₁, s₂` (no premise; `Rep` is not required), `∃ o, cmp(s₁, s₂) = ok o ∧ o = sha1Cmp (F s₁) (F s₂)`. Here `F s` takes the fields in declaration order:

* `state.state`, the five words;
* `blocks.len`;
* `blocks.block`, all 64 bytes;
* `len`.

`sha1Cmp` combines three comparisons with `thenCmp`:

* `state`: derived `Ord` on `[u32; 5]`, which is lexicographic over the five unsigned words.
* `blocks`: the release's custom `Blocks::cmp`, which is the tuple order on `(len, &block[..])`. That is `compare len` and then `lexCmpNat` over the 64 bytes as unsigned values.
* `len`: `compare` on the `u64` value.

Because the component lengths are fixed (5 and 64), this equals `lexCmpNat (sha1Key x) (sha1Key y)` over the flat sequence `state ++ [blocks.len] ++ block ++ [len]`. That fact holds for the definitions; it is not a separate implementation obligation.

`partial_cmp(s₁, s₂) = ok (Some (cmp s₁ s₂))`. The derived `lt`/`le`/`gt`/`ge` agree with it. Rust's derived `PartialOrd` on a struct compares fields with `partial_cmp`, and every field here returns `Some`.

Like equality, this order observes stale buffer bytes at positions `≥ blocks.len` (finding SHA1-004). So it is not a function of the represented message. This is the release order stated precisely. It replaces nothing: L-SHA1-LAWS still applies, and E-SHA1-OBS and E-SHA1-RESET remain refuted expectations.

### C-DORD-PARTIAL (`PartialOrd` for `Digest`)

For every `d₁, d₂`, `partial_cmp(d₁, d₂) = ok (Some o)`, where `o = digestCmp (w d₁) (w d₂)`, which is the result of C-DORD. `lt`/`le`/`gt`/`ge` agree with it.

### C-FROM-SLICE and C-FROM-STR (`Sha1::from` at its two required instances)

* **C-FROM-SLICE** `D = &[u8]`. The instance resolves through the blanket `impl AsRef<U> for &T` to `impl AsRef<[T]> for [T]`, whose `as_ref` is the identity on the slice. Let `x` be the bytes of the slice, `x = data.map (·.bv)`. If `inDomain x`, then `∃ s, Sha1::from::<&[u8]>(data) = ok s ∧ Rep(s, x)`.
* **C-FROM-STR** `D = &str`. The instance resolves through the blanket `&T` impl to `impl AsRef<[u8]> for str`, which is `str::as_bytes`. Let `x` be the UTF-8 encoding of the string, `x = Sha1Spec.strBytes s` (`String.toUTF8`). If `inDomain x`, then `∃ s', Sha1::from::<&str>(s) = ok s' ∧ Rep(s', x)`.
* Each is the documented statement "making a new Sha1 object and calling update on it once", specialised to its instance. A theorem about the generic body with an abstract `as_ref` counts only if it is instantiated with checked or ledgered models of these two `as_ref` implementations.

### Trust note

The comparison contracts require models of:

* the derived tuple, struct and array `Ord`/`PartialOrd`;
* slice `Ord` on `[u8]`;
* integer `cmp`.

If the Aeneas library lacks one of these, it is an extraction or model blocker to record. It must not be replaced by an assumption about the application impl.

## Specification changes

* **2026-12-15.** Corrected the sentence after the `Absorbed` definition, following a finding by the independent reviewer. It previously said that `Rep(s, m)` determines `m` uniquely. That is false, because `hashBlocks H0` maps the 2^512 possible one-block prefixes into 2^160 chaining values and so is not injective. It now says that `Rep` determines `|m|`, the buffered tail and the chaining value of the processed prefix, but not the prefix itself. No contract, definition or Lean file changed, and no theorem depended on the sentence.
* **2026-12-15 (round 2).** Added the section "Round 2 additions (2026-12-15)" and the self-contained helper file `proofs/Sha1SpecOrd.lean`, at the primary's request for full method coverage. The new contracts are:
  * C-SHA1-ORD, which states the release field order and the custom `Blocks::cmp`, and notes that it observes stale bytes (SHA1-004).
  * C-DORD-PARTIAL.
  * C-FROM-SLICE and C-FROM-STR, which make C-FROM precise for its two required instances.

  No existing contract, definition or Lean file changed.
