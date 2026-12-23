# Trusted boundary of the Creusot profile (bit-set 0.11.1)

Role: proof implementer's ledger. Every trusted item that a proved goal of this
profile may rely on is listed here. No application code (bit-set or vendored
bit-vec) is `trusted`.

## 1. Std models written in this profile (`src/bit_vec/std_models.rs`, `extern_spec!`)

These are the only `extern_spec!` items added by this profile. They are
trusted, compiled only under `cfg(creusot)`, and stated for the target
`aarch64-apple-darwin` (the statements do not depend on the target).

| ID | Std item | Exact contract | Domain | Does not guarantee |
| --- | --- | --- | --- | --- |
| S1 | `u32::count_ones(self) -> u32` | `result@ == pop_prefix(self, 32)` where `pop_prefix(x, n)` = number of `k < n` with `x.nth_bit(k)` (`nth_bit` = Why3 `BV32.nth`, bit `k` from the least significant bit) | all `u32` | nothing beyond the value; marked `#[check(ghost)]` (pure, total) |
| S2 | `u32::count_zeros(self) -> u32` | `result@ == 32 - pop_prefix(self, 32)` | all `u32` | as S1 |
| S3 | `u8::count_ones`, `u8::count_zeros` | `pop_prefix(self, 8)`, `8 - pop_prefix(self, 8)` | all `u8` | only reached through the vendored `impl BitBlock for u8` (`bits` is the only u8 method bit-set uses) |
| S4 | `Vec::<T, A>::truncate(&mut self, len)` | `(^self)@ == if len@ < self@.len() { self@.subsequence(0, len@) } else { self@ }` | all `T`, `A: Allocator` | capacity, drop order of removed elements, allocator behaviour |
| S5 | `u8::reverse_bits(self) -> u8` | `forall k in 0..8: result.nth_bit(k) == self.nth_bit(7 - k)` | all `u8` | nothing beyond the value; used only by the adapted `util::reverse_bits` (A5) |

Each statement matches the Rust `core`/`alloc` documentation: `count_ones`
"returns the number of ones in the binary representation", `count_zeros` the
number of zeros, `truncate` "keeps the first `len` elements and drops the rest;
no effect if `len` is greater or equal to the vector's current length",
`reverse_bits` "reverses the order of bits in the integer; the least significant
bit becomes the most significant bit".

Relation to the Aeneas premise T5 (`LawfulU32`): the u32 `BitBlock` impl is
vendored and its methods are **proved** against their contracts (`bits = 32`,
`bytes = 4` via the default method, `zero = 0`, `one = 1`, `from_byte` = zero
extension, `count_ones` = `pop_prefix(self, 32)`, `count_zeros` =
`32 - pop_prefix`). The operators (`+ - & | ^ ! << >> %`, `|=`) are Rust
primitive operations after the B := u32 instantiation (A1) and are given
semantics by Creusot's built-in integer/bit-vector theories, not by a trusted
law. What still rests on a std model: the value of `u32::count_ones` /
`count_zeros` (S1/S2) and `u8::reverse_bits` (S5).

## 2. creusot-std 0.14.0 specifications relied upon

The registry package `creusot-std 0.14.0` (checksum pinned in `Cargo.lock`,
archive re-checked by `scripts/verify.py`) provides `extern_spec!` contracts
that are trusted to match the Rust standard library. The ones reached by proved
goals here:

- `Vec`: `new`, `with_capacity`, `len`, `push`, `capacity` (`result >= len`),
  `reserve`/`reserve_exact`/`shrink_to_fit` (contents unchanged), `clear`,
  `Extend::extend` (appends what the iterator produces), `Index`/`IndexMut`,
  `Deref`, `Clone::clone`, `IntoIterator for &mut Vec`, `alloc::vec::from_elem`
  (the `vec![x; n]` macro).
- slices: `len`, `get`, `Index<RangeFrom>`, `iter`, `slice::Iter`/`IterMut`
  `next`/`size_hint` and their `IteratorSpec`.
- iterators: `Iterator::next` (trait contract), `Range<usize>`, `iter::repeat`
  + `Repeat`, `Take`, `Enumerate`, `Option::{map, cloned, expect, unwrap_or}`,
  `cmp::min`, `usize::{checked_add, checked_mul, saturating_mul}`.
- `Clone for u32`, `From<u8> for u32` (`result@ == value@`), `From<T> for T`.
- built-in Why3 theories for machine integers (`creusot.int.UInt32BW` etc.,
  hashed through the prelude in `toolchain.lock.json`).

## 3. Premises from the frozen specification

- **T1** (caller-supplied values satisfy I): explicit `requires valid()` on the
  `BitSet`/`BitVec` arguments whose bodies rely on I; every constructor and
  mutator **proves** `valid()` of its output. Not a trusted axiom: it is a
  visible precondition of each contract.
- **T2** (capacity): only the creusot-std `Vec::capacity >= len` fact is used;
  capacity growth from `reserve` is not claimed.
- **T3** (allocation succeeds): Creusot does not model allocation failure;
  `with_capacity`/`push`/`reserve`/`extend` are assumed to return.
- **T4** (core/alloc models): replaced by section 2 above (creusot-std) plus S1-S5.
- **T5** (`LawfulU32`): see section 1 — discharged for the operators and the
  `BitBlock` method contracts, except the std values S1/S2 (and S5 for
  `from_bytes`).

## 4. Panics

Creusot proves absence of panics under the preconditions. The frozen
specification's panic contracts (C4 `fail` when `8·len > usize::MAX`, C23c
`insert(usize::MAX)`) are not provable as outcomes; they appear as
preconditions that exclude exactly that domain (see `specification.md`). The
panic behaviour itself is covered only by the Aeneas profile and native tests.
