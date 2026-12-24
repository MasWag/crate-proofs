# Release correspondence

The proof subject is the annotated copy in [src/](src/) of the checksum-pinned release (`../source.lock.json`, archive SHA-256 `bbfa15b3dddfee50a0fff136974b3e1bde555604ba463834a7eb7deb6417705d`, restored to `../.work/source/src`). Line numbers below refer to the release files. The copy is a separate artifact from the release: equivalence between the two is argued here by review and observed by the native comparison, not proved.

## Additions that do not change run-time behaviour

* `extern crate creusot_std` and imports of its attribute macros and traits; `mod spec` (proof-only logic and checked lemmas) and `mod models` (trusted standard-library models), both `#[cfg(creusot)]`.
* `#[requires]`, `#[ensures]`, `#[invariant]`, `snapshot!` ghost values and `proof_assert!` statements. In native builds these expand to nothing or to zero-sized ghost values.
* `simd.rs`: contracts on `Add` and `BitXor` for `u32x4`, and `#[requires]` shift-amount bounds on the unused `Shl`/`Shr` impls (the release panics in debug builds for amounts ≥ 32 and the proof build has no caller).

## Proof-build exclusions (`cfg(creusot)` only; native build unchanged)

| Release lines | Item | Reason |
| --- | --- | --- |
| lib.rs 55, 67, 82, 542; simd.rs 30 | `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash` derives (and `Debug` on `DigestParseError`) | Excluded by the specification; derived comparisons need a `DeepModel` (release probe 1). Covered on the Aeneas side. |
| lib.rs 508–533 | Manual `PartialEq`, `Ord`, `PartialOrd`, `Eq`, `Hash` for `Blocks` | Excluded comparisons/hash. |
| lib.rs 545, 575, 584 | `Display`/`Debug` impls | Excluded (`Formatter`). |
| lib.rs 121–129, 138–146 | `Sha1::from`, `Sha1::update` | Not proved; blocker in [results.md](results.md#blocked-contracts). Excluded so that the run contains only closed targets. |
| lib.rs 558–573 | `FromStr for Digest` | Not attempted in this run (priority P4); see results. |

The derive lists are split into `#[derive(Clone, Copy, Default)]` plus `#[cfg_attr(not(creusot), derive(...))]`. Derive order has no semantic effect.

## Executable adaptations (both builds)

| ID | Release lines | Release code | Annotated copy | Equivalence argument |
| --- | --- | --- | --- | --- |
| A1 | lib.rs 92–98 (`as_block`) | `unsafe { assert!(input.len() == 64); &*(input.as_ptr() as *const [u8; 64]) }` | `assert!(input.len() == 64);` then `<&[u8; 64]>::try_from(input).unwrap()` | The same `assert!` runs first, so both panic exactly when `input.len() != 64`, with the same message. Otherwise `try_from` succeeds and returns a reference to the same 64 bytes (same address); the `unwrap` cannot fail. |
| A2 | lib.rs 236 (`Blocks::input`) | `for chunk in input.chunks(64) { body }` | `let mut chunks_rest = input; while !chunks_rest.is_empty() { let chunk_size = cmp::min(chunks_rest.len(), 64); let (chunk, chunks_tail) = chunks_rest.split_at(chunk_size); chunks_rest = chunks_tail; body }` | This is `core::slice::Chunks::next` for chunk size 64 (`if v.is_empty() { None } else { let sz = min(v.len(), size); let (fst, snd) = v.split_at(sz); v = snd; Some(fst) }`). It yields `input[64k .. min(64k+64, len)]` for `k = 0, 1, …` while `64k < len`, in order, and no chunk for empty input (Q-C3): every chunk but possibly the last has length 64 and is passed to `f`; a shorter last chunk is copied into the buffer and sets `self.len`; the loop body is unchanged. |
| A3 | lib.rs 164, 168, 171, 225, 240 | `dst.clone_from_slice(src)` on `[u8]` | `dst.copy_from_slice(src)` | For `u8` (`Copy`, `Clone` is a copy) both write the source bytes and both panic exactly when the lengths differ. |
| A4 | lib.rs 164, 168, 169, 171–173, 225, 240 | Array range indexing | Unchanged | Modeled by M-ARRAY-INDEX / M-ARRAY-INDEX-MUT ([assumptions.md](assumptions.md)). |

Kept unchanged, as the specification requires: the generic `F: FnMut(&[u8; 64])` parameter of `Blocks::input`, the round structure of `Sha1State::process` including `words.iter_mut().enumerate()`, the SIMD-emulating helpers, and the body of `digest` apart from A3. (The closure in `update` is unchanged in the native build; `update` is excluded from the proof build.)

## Ghost-only restructuring

None beyond the additions above: no executable expression was reordered or rebound.

## Native comparison

[native/comparison.rs](native/comparison.rs), run by [scripts/native-comparisons.sh](scripts/native-comparisons.sh) inside each verification run, compiles the unchanged release and the annotated copy (native build, all items present) with Rust 1.94.1, in a debug build with overflow checks and in an optimized build, and compares: digests and `Display`/`Debug` text for every length 0–600 with random contents, as one update, random splits and byte-by-byte updates; `Sha1::from` on bytes and `&str`; `reset` and `clone`; the FIPS `"abc"` vector; 20,000 hex round trips through `FromStr`, mutated hex strings and the release quirks (`+` prefix, multi-byte characters that panic, both sides compared through `catch_unwind`). These finite observations support the correspondence; they are not a formal equivalence.

## Specification correspondence notes

* `Chain` ([src/spec.rs](src/spec.rs)) peels the last call and quantifies the block reference existentially. In Creusot a `&[u8; 64]` is modeled by its 64 bytes, so `b@ = cs[j]` determines `b` and the existential equals the specification's "any `b`".
* C-INPUT's `ensures Chain(f, bs, ^f)`: `f` is passed by value, so the copy states `exists g. Chain(f, bs, g) && resolve(g)`, Creusot's standard form for a consumed `FnMut` (the final state is the dropped closure, whose captured borrows are resolved).
* `pad(m)` is stated as `pad(m, bits)` with a `u64` `bits` satisfying `bits@ = 8·|m|`; under `inDomain(m)` this `u64` exists and is unique, so the C-DIGEST postcondition quantifies over it. `be64`, `mw` and `digest_bytes` are written with shifts and truncating casts; each denotes the arithmetic big-endian definition in the specification (disjoint bit fields).
* `rnds4` takes a selector (0, 1, 2) for `g`; `round_x4` returns the `i = 3` branch for every `i ∉ {0,1,2}`, while the Rust function requires `0 ≤ i ≤ 3`.
* `rep` uses creusot-std's `ext_eq` for its two sequence equalities; `ext_eq` is equivalent to `==` (Why3 `seq.(==)`).

## Equality in the compression proof

The `sha1msg2` and `sha1_digest_round_x4` postconditions use `same4(x, y)`.
Its complete definition is `x == y`. Creusot's `logic(open, indirect)`
emits a named predicate and its defining equation, keeping repeated terms
shared during verification. The equality, release operations, round order,
and definition of `compress_code` are unchanged. No trusted item was added.
