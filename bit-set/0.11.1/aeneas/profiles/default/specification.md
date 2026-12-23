# bit-set 0.11.1 functional contracts (Aeneas + Lean, profile `default`)

Role: the specification designer wrote this document. It did not consult any proof work. It does not say which contracts are proved. The theorem inventory, the audit and `results.md` decide that. The contracts come from the crate's rustdoc and examples, the README, the bit-vec documentation, standard finite-set semantics and the contracts of the Rust `core`/`alloc` traits involved. Each boundary item in §7 was checked against the release source and is classified as **contract**, **premise** or **candidate finding**.

## 1. Scope and identity

| Item | Value |
| --- | --- |
| Crate | `bit-set` 0.11.1 (crates.io) |
| Archive | `https://static.crates.io/crates/bit-set/bit-set-0.11.1.crate`, SHA-256 `56d87354e4229f54a44f7bf2435906a4656dba36026ab6eaca629a2c436a691c` (file inventory in `source.lock.json`) |
| Release commit | `cd5b4392be151fb507f3bdbf71ce1e73885dbc28` of `contain-rs/bit-vec`, `path_in_vcs = "set"` |
| Source files in scope | `src/lib.rs`, `src/set.rs`, `src/iter.rs`, `src/util.rs` (private `blocks_for_bits`, `match_words`) |
| Target | `aarch64-apple-darwin`; `usize` is 64 bits. Write `U = 2^64`, so `usize::MAX = U − 1` |
| Extraction features | `--no-default-features` (`no_std` + `alloc`). The `std` feature only forwards to `bit-vec/std` and adds `extern crate std`, which bit-set never uses. `serde`, `borsh` and `miniserde` are off |
| Native tests | `cargo test` with default features, and `cargo test --all-features`. Both run unit, integration (`tests/set.rs`, `tests/serialization.rs`) and doc tests from the version's own workspace and lockfile. Inherited ancestor `.cargo/config.toml` is a verification input and must be isolated or recorded (repository AGENTS.md). Native tests are reported separately from formal proof |
| Dependency | `bit-vec` 0.10.1 from the release `Cargo.lock` (checksum `5727b15fa97d4f4fee0a3b7c3d550ed0269f54329207b86388de918604e31269`), with `default-features = false` |

Correspondence. Contracts are about the release bodies, extracted unchanged. A Rust source adaptation is outside this profile. If one becomes necessary, it must be disclosed, and its equivalence to the release must be tracked separately from closed goals.

### 1.1 bit-vec trust boundary

bit-vec is an external crate. Its bodies may be extracted transparently together with bit-set. The boundary is as follows.

**D, which must be derived from extracted bodies.** No hand-written model, axiom or opaque declaration may stand in for these. If a body in D cannot be extracted, every contract that depends on it stays open, and the blocker is recorded.

- `BitVec::{len, get, set, grow, truncate, fill, none, remove_all, blocks, storage, storage_mut, set_len, capacity, reserve, reserve_exact, shrink_to_fit, from_elem(_general), with_capacity_general, from_bytes(_general), new(_general)}`
- `Default`, `Clone::{clone, clone_from}` and `Index<usize>` for `BitVec`
- `Blocks::{next, size_hint}`
- the private helpers `blocks_for_bits`, `mask_for_bits`, `fix_last_block`, `last_block_mut_with_mask`, `ensure_invariant`, `util::reverse_bits` and `REVERSE_TABLE`
- the `BitBlock` impls (`bits`, `bytes`, `from_byte`, `count_ones`, `zero`, `one`) for every block type a theorem claims

All of the following are theorems, never assumptions:

- the bit-position reading of `get` and `set` (bit `i` is bit `i mod w` of block `⌊i/w⌋`, counted from the least significant bit)
- the bit order of `from_bytes`
- the fact that every operation in D preserves invariant I when it is given a valid input

**T, which may only be assumed.** Every use must be listed in `results.md`.

- **T1 (type invariant).** Every `BitVec` or `BitSet` that a caller supplies satisfies I (§2). This covers `self` and `other` arguments, the argument of `from_bit_vec(_general)`, and the value written back through `get_mut`. Justification: the fields of `BitVec` are private. bit-vec's safe API maintains I (its source comments call these invariants (2) and (3)), and since 0.10.0 deserialization validates I. Only the `unsafe` functions `storage_mut` and `set_len` can break it. T1 is a precondition. bit-set itself calls `storage_mut` and `set_len`, so each bit-set operation must **prove** that its outputs satisfy I.
- **T2 (capacity).** `Vec::capacity` returns some `usize`. `Vec::{with_capacity, reserve, reserve_exact, shrink_to_fit}` leave the length and elements unchanged. The Aeneas `Vec` model has no capacity component. Any statement about capacity values is therefore unexpressible and is left to native tests.
- **T3 (allocation).** Allocation succeeds. Aeneas models `Vec` lengths up to `usize::MAX` elements and has no notion of out-of-memory, `handle_alloc_error` or the `isize::MAX`-byte limit. Contracts describe the behaviour when allocation succeeds.
- **T4 (core/alloc models).** The Aeneas Lean library supplies the models of primitive integer arithmetic, bit operations, `count_ones`, `u8::reverse_bits`, `Vec`/slice indexing, push, extend, truncate, clear and clone, `slice::Iter`, and the iterator adapters used (`Enumerate`, `Chain`, `Repeat`, `Take`, `Skip`, `Zip`, `Map`, `Rev`, `TakeWhile`, `Cloned`, and `Iterator::{all, fold, sum, count, cmp, eq}`). It also models `Option::{unwrap_or, zip, map, is_none, expect}`, `cmp::{min, max}` and the `vec!` macro. These models are trusted to match the documented std semantics. Each must be a Lean definition, not an `axiom`; the audit permits only `propext`, `Classical.choice` and `Quot.sound`. `results.md` must list the ones used.

## 2. Abstract model

Fix a block type `B` with `w = B::bits()`. A value `s : BitSet<B>` has one field, `bit_vec : BitVec<B>`, which in turn has the fields `storage : Vec<B>` (length `L`) and `nbits : usize`.

- `bit(s, i) := (storage[⌊i/w⌋] >> (i mod w)) & 1 = 1`, for `i < w·L`
- **Invariant I(bv):**
  - (I1) `L = ⌈nbits / w⌉`
  - (I2) for every `i` with `nbits ≤ i < w·L`, `bit(i)` is false
  - I2 is equivalent to: when `nbits mod w ≠ 0`, the last block shifted right by `nbits mod w` is zero.
  - Write `Valid(s) := I(s.bit_vec)`.
- **elems(s) := { i ∈ ℕ | i < nbits ∧ bit(s, i) }.** This is a finite set of naturals, each `< nbits ≤ U − 1`. It must coincide with the public observation `get_ref().get(i) = Some(i ∈ elems(s))` for `i < nbits` and `None` otherwise. The proof derives this from `BitVec::get` (D).
- **nbits(s) := s.bit_vec.nbits**, observable as `get_ref().len()`. The block count is `L(s)`. Capacity is not in the model (T2).
- `card(S)` is the cardinality of a finite set and `len(xs)` the length of a list. `enum(S)` is the strictly increasing list of a finite set `S`. `lex(xs, ys) : Ordering` is the lexicographic comparison used by `Iterator::cmp`:
  - `lex([], []) = Equal`
  - `lex([], _::_) = Less`
  - `lex(_::_, []) = Greater`
  - otherwise compare the heads, and recurse on the tails when they are equal.
- **Equality.** `PartialEq`, `Eq`, `PartialOrd`, `Ord` and the set predicates observe `elems` only. `nbits`, `L` and capacity are not part of equality. For example, `BitSet::from_bytes(&[0]) == BitSet::new()`, as in the release test `test_bit_set_eq`.
- **Size premises.** These are used only where a contract below names them.
  - P-SIZE(s): `nbits(s) ≤ U − w`. Given I1, this is equivalent to `w·L(s) ≤ U − 1`.
  - P-BYTES(bytes): `8·bytes.len() ≤ U − 1`.
  - The proof must not add premises that this document does not state.

**Block types.** `B = u32` is the default type parameter. It is the only type that `new`, `with_capacity`, `from_bit_vec` and `from_bytes` produce. Contracts are parametric in `w`. They apply to `B ∈ {u8, u16, u32, u64, usize}` (`w ∈ {8, 16, 32, 64, 64}`) with bit-vec's own `BitBlock` impls. `BitBlock` is a public, unsealed trait, so a user impl could violate the arithmetic laws (for example `bits() = 0` would divide by zero in `blocks_for_bits`). User impls are excluded.

A proof may cover only `u32`, but then every `*_general` and generic row in `results.md` must say "B = u32 only". Coverage of other block types needs one of two things:

- a per-type theorem, or
- a parametric theorem over a lawfulness predicate on the `BitBlock` instance, discharged from the extracted impl of each block type claimed.

**Statement form.** Each contract has the total-success form `∃ out, f args = ok out ∧ Φ(out)`. For a `&mut self` method, `out` contains the return value and the final `self`. For `&mut` returns (`get_mut`), it also contains the backward function. A panic contract has the form `∃ e, f args = fail e`. Every contract below implicitly assumes T1 on its inputs, and every output `BitSet` or `BitVec` must also satisfy `Valid`/I (output validity, **proved**).

## 3. Constructors and representation access

Throughout, `n := nbits(s)` and `E := elems(s)`.

| # | API | Contract |
| --- | --- | --- |
| C1 | `new()`, `new_general()`, `Default::default()` | `E' = ∅`, `nbits = 0`, `L = 0` |
| C2 | `with_capacity(k)`, `with_capacity_general(k)` | for every `k : usize` (under T3): `E' = ∅`, `nbits = k`, `L = ⌈k/w⌉`. The documented `capacity() ≥ k` is unexpressible (T2), and `get_ref().len() = k` is observable (§7 B9) |
| C3 | `from_bit_vec(bv)`, `from_bit_vec_general(bv)` | given I(bv): `s.bit_vec = bv` exactly, so `E' = {i < bv.len() ∣ bv.get(i) = Some(true)}` and `nbits = bv.len()` |
| C4 | `from_bytes(b)`, `from_bytes_general(b)` | if P-BYTES(b), with `m = b.len()`: `nbits = 8m`, `L = ⌈8m/w⌉`, and `E' = { 8k + j ∣ k < m, j < 8, (b[k] >> (7 − j)) & 1 = 1 }` (byte `k`, MSB first, holds element `8k`). Examples: `[0b11010000] ↦ {0, 1, 3}`; `[0b01101000] ↦ {1, 2, 4}`; `[] ↦ ∅`. If ¬P-BYTES(b), the result is `fail` (the `checked_mul(...).expect("capacity overflow")` panic in bit-vec; §7 B8) |
| C5 | `into_bit_vec(s)` | returns `s.bit_vec` exactly. Hence `into_bit_vec(from_bit_vec(bv)) = bv` and `bv.get(i) = Some(i ∈ E)` for `i < n` |
| C6 | `get_ref(s)` | returns `s.bit_vec` |
| C7 | `get_mut(s)` | the forward value is `s.bit_vec`. The backward function, given `bv'`, returns the `BitSet` whose `bit_vec = bv'`. T1 obliges the caller to supply I(bv'), after which `elems = {i < bv'.len() ∣ bv'[i]}` and `nbits = bv'.len()`. A `bv'` broken by unsafe `storage_mut`/`set_len` is outside scope |
| C8 | `capacity(s)` | `∃ c, capacity s = ok c`. `s` is unchanged and `c` is unconstrained (T2). The documented "inserting any element below `c` does not reallocate" is unexpressible |
| C9 | `reserve_len(s, k)`, `reserve_len_exact(s, k)` | for every `k` (under T3): `E`, `nbits` and the storage contents are unchanged, including the no-op branch `k < n`. The capacity growth is unexpressible (T2) |
| C10 | `shrink_to_fit(s)` | precondition: `E = ∅ ∨ max E < U − w` (implied by P-SIZE). Result: `E' = E` and `nbits' = 0` if `E = ∅`, else `nbits' = w·(⌊max E / w⌋ + 1)`; `L' = nbits'/w`. Both `nbits' > n` and `nbits' < n` are possible (§7 B7) |

## 4. Set operations and queries

| # | API | Contract |
| --- | --- | --- |
| C11 | `union_with(a, b)` | `E' = E_a ∪ E_b`, `nbits' = max(n_a, n_b)`, `L' = max(L_a, L_b)`; `b` is unchanged |
| C12 | `intersect_with(a, b)` | `E' = E_a ∩ E_b`, `nbits' = max(n_a, n_b)` (`a` still grows to `b`'s length) |
| C13 | `difference_with(a, b)` | `E' = E_a \ E_b`, `nbits' = max(n_a, n_b)` |
| C14 | `symmetric_difference_with(a, b)` | `E' = E_a △ E_b`, `nbits' = max(n_a, n_b)` |
| C15 | `count(s)`, deprecated `len(s)` | return `card(E)`; no size premise |
| C16 | `is_empty(s)` | returns `E = ∅` (and `true` for `nbits > 0` with no set bits) |
| C17 | `make_empty(s)`, deprecated `clear(s)` | `E' = ∅`, `nbits' = n`, `L' = L` |
| C18 | `reset(s)` | `E' = ∅`, `nbits' = 0`, `L' = 0` |
| C19 | `contains(s, v)` | for **every** `v : usize`, including `v ≥ n` and `v = U − 1`: returns `v ∈ E`; `s` is unchanged |
| C20 | `is_disjoint(a, b)` | returns `E_a ∩ E_b = ∅` |
| C21 | `is_subset(a, b)` | returns `E_a ⊆ E_b`, for any `n_a`, `n_b` |
| C22 | `is_superset(a, b)` | returns `E_b ⊆ E_a` |
| C23 | `insert(s, v)` | (a) If `v ∈ E`: returns `false` and `s` is unchanged (exact representation). (b) If `v ∉ E` and `v < U − 1` (under T3): returns `true`, `E' = E ∪ {v}`, `nbits' = max(n, v + 1)`. (c) If `v = U − 1`: `fail` (§7 B1). Since `v ∈ E` implies `v < n`, cases (a) and (b) both give `nbits' = max(n, v+1)` |
| C24 | `remove(s, v)` | for every `v`: returns `v ∈ E`, `E' = E \ {v}`, `nbits' = n`, `L' = L`. If `v ∉ E`, `s` is unchanged |
| C25 | `truncate(s, e)` | for every `e`: `E' = E ∩ [0, e)`, `nbits' = min(n, e)`, `L' = ⌈nbits'/w⌉`. If `e ≥ n`, `s` is unchanged |

Core algorithms that must be explicit in the coverage ledger: the private `other_op`/`match_words` block loop behind C11–C14 (including its `debug_assert!`, which must be discharged if extracted, never assumed); `BlockIter::next`/`count`/`size_hint` and `TwoBitPositions` (§5); `is_subset`; `count`; `shrink_to_fit`; and `insert` via `BitVec::grow`/`set`. Builder or accessor theorems (C1–C9) do not establish these.

## 5. Iterators

Constructors and their target sets `S`:

| Constructor | `S` |
| --- | --- |
| `iter(s)` and `IntoIterator for &BitSet` (`into_iter = iter`) | `E` |
| `union(a, b)` | `E_a ∪ E_b` |
| `intersection(a, b)` | `E_a ∩ E_b` |
| `difference(a, b)` | `E_a \ E_b` |
| `symmetric_difference(a, b)` | `E_a △ E_b` |

The iterator types are `Iter`, `Union`, `Intersection`, `Difference` and `SymmetricDifference`. Their fields are private, so the contracts quantify over **reachable states**. A reachable state is the constructor's result followed by any number `k ≥ 0` of `next` calls, together with clones of such states. Let `xs = enum(S)` and `r_k = drop k xs`.

| # | Method | Contract |
| --- | --- | --- |
| C26 | constructor | returns `ok` and holds no `fail` paths |
| C27 | `next` | The `(k+1)`-th call returns `Some(xs[k])` if `k < len(xs)`, and otherwise `None`. Every later call returns `None` again (fused behaviour of the concrete types). The sequence is therefore strictly increasing and enumerates exactly `S` |
| C28 | `size_hint` | at state `k`, returns `(lo, hi)` with `lo ≤ len(r_k)`, and `hi = Some u ⇒ len(r_k) ≤ u`. Premise: for `Iter`/`Union`/`Difference`/`SymmetricDifference`, P-SIZE holds for every input set (the `(1 + h) * B::bits()` product; §7 B3). `Intersection` needs no size premise. The release values are `(0, Some((1+h)·w))` and `(0, Some(n))` with `n` the countdown (§7 B5). Only the bounds are the contract |
| C29 | `count` | at state `k`, returns `len(r_k)`. For `Intersection`, `count` ignores the countdown `n` and still equals `len(r_k)`. No size premise |
| C30 | derived `Clone` | the clone of a state-`k` iterator behaves as a state-`k` iterator over the same `S` |

The provided `Iterator` methods (`nth`, `last`, `fold`, `collect`, …) are std code, not crate code. They follow from C27 by std's documented semantics and are not separately in scope.

## 6. Traits on `BitSet`

| # | Impl | Contract |
| --- | --- | --- |
| C31 | `Clone::clone(s)` | returns `c` with `c.bit_vec.nbits = n` and the same storage list (exact representation), so `elems(c) = E` (under T3) |
| C32 | `Clone::clone_from(d, s)` | `d'` has `s`'s exact representation; `s` is unchanged |
| C33 | `FromIterator<usize>::from_iter`, `Extend<usize>::extend` | the iterator instance must return `ok`, yield exactly a finite list `xs` and then `None`. This is a premise on the user-supplied trait instance, and a theorem must name a concrete iterator type or carry this premise. The behaviour is equivalent to `insert` left to right. If every `x ∈ xs` satisfies `x < U − 1`: `extend` gives `E' = E ∪ set(xs)` and `nbits' = max(n, 1 + max xs)` (`n` if `xs = []`), and `from_iter = extend(default())`. If some `x = U − 1`: `fail` (C23c) |
| C34 | `PartialEq::eq(a, b)` | returns `E_a = E_b`, independent of `nbits`/`L`. `Eq` follows: `eq` is reflexive, symmetric and transitive |
| C35 | `Ord::cmp(a, b)` | returns `lex(enum E_a, enum E_b)`, independent of `nbits`. Derived obligations: `cmp` is a total order (antisymmetric, transitive, total), `cmp(a, b) = Equal ⇔ eq(a, b)`, and `cmp(b, a) = reverse(cmp(a, b))`. Example: with `a = {0, 2, 6}`, `cmp(a, ∅) = Greater` and `cmp(from_bytes([0]), new()) = Equal`, as in the release test `test_bit_set_cmp` |
| C36 | `PartialOrd::partial_cmp(a, b)` | returns `Some(cmp(a, b))` |

Excluded impls:

- `Debug` and `Display` produce `Formatter` output, which is outside the model, and `Debug` deliberately exposes `nbits` and storage.
- `Hash` writes to `Hasher` state, which is outside the model. Informally, it hashes the element sequence, which is consistent with C34, but this is not claimed.
- The `serde`, `borsh` and `miniserde` derives belong to serialization frameworks. Their features are off during extraction, and only native tests exercise them.

## 7. Boundary analysis (from release source)

| ID | Item | Status | Analysis |
| --- | --- | --- | --- |
| B1 | `insert(usize::MAX)` | **candidate finding** (undocumented panic) and **contract** C23c | `contains(U−1)` is always false because `n ≤ U−1`. With `len = 0`, `value − len + 1` overflows: a debug build panics on add overflow; a release build wraps to `grow(0)` and then `BitVec::set` panics with `index out of bounds`. With `len > 0`, `grow(U − len)` panics with "capacity overflow" from `checked_add`, before any allocation, in both build modes. The rustdoc for `insert` mentions no panic, and the value cannot be represented as an element. Reproducer: `BitSet::new().insert(usize::MAX)` in debug and in release; `{ let mut s = BitSet::new(); s.insert(0); s.insert(usize::MAX) }`. Both are expected to panic. Check the message in each mode and record it |
| B2 | Arithmetic in `count` / `BlockIter::count` | **contract** (no premise) | The running sums are bounded by `card(S) ≤ max nbits ≤ U − 1` under I, so there is no overflow. The proof must derive this bound |
| B3 | `BlockIter::size_hint` `(1 + h) * B::bits()` | **premise** P-SIZE (latent, not natively reproducible) | Here `h ≤ max(L) − 1`. Overflow happens iff `L·w ≥ U`, i.e. `nbits > U − w`. That is within the `Vec<B>` type limit but needs an allocation of at least `2^61` bytes (unattainable on the target). The Aeneas `Vec` model allows it, hence the premise. In a release build the product would wrap to a too-small upper bound, which breaks the `size_hint` law. A debug build panics. No native reproducer is feasible. Record it as a latent issue, not a confirmed finding |
| B4 | `head_offset += B::bits()` and `head_offset + count_ones(k)` | **contract** | The offset is incremented only after a further block is fetched. So `head_offset ≤ (L−1)·w < nbits ≤ U − 1`, and each yielded value is `< nbits`. `!head + 1`, `head − 1` and `lsb − 1` run only for `head ≠ 0`, so they do not overflow. The proof must derive all of this |
| B5 | `Intersection.n` countdown | **contract** | `n₀ = min(n_a, n_b) ≥ card(E_a ∩ E_b)` under I. After `k` yields, `n ≥ len(r_k)`, so the early `None` never truncates the sequence and `(0, Some(n))` is a valid hint. `n` is checked against `0` before it is decremented, so there is no underflow |
| B6 | `Ord`/`Eq` between sets with different `nbits` | **contract** C34/C35 | Both traverse the element sequences only; padding blocks are zero under I |
| B7 | `shrink_to_fit` changes `nbits` | **candidate finding** (documentation mismatch) and **contract** C10 | The rustdoc says it "truncates the underlying vector to the least length required". The release instead sets `nbits` to a block multiple, which can **raise** `get_ref().len()`. Reproducer: `let mut s = BitSet::from_bytes(&[0x80]); assert_eq!(s.get_ref().len(), 8); s.shrink_to_fit(); assert_eq!(s.get_ref().len(), 32);`. Similarly, `insert(0)` on `new()` followed by `shrink_to_fit()` gives a length of 32 instead of 1. `elems` and I are preserved. Separately, `trunc_len * B::bits()` overflows only when `max E ≥ U − w`; this is a latent case under the same conditions as B3 and is covered by C10's precondition |
| B8 | `from_bytes` length overflow | **premise** P-BYTES and panic contract (C4) | bit-vec computes `bytes.len().checked_mul(8).expect("capacity overflow")`. A slice of `≥ 2^61` bytes cannot be created soundly on the target, so there is no native reproducer. In the model, the `fail` branch is stated, not assumed away |
| B9 | `with_capacity(k)` sets `nbits = k` | **contract** C2 (observation, not a finding) | It differs from `BitVec::with_capacity`, which gives length 0. This is consistent with "initially no contents", and the doc example checks only the capacity |
| B10 | `*_with` operations grow `self` to `other`'s length | **contract** C11–C14 | This includes `intersect_with` and `difference_with`, even though `card(E')` does not grow |
| B11 | Large `insert` / `with_capacity` / `reserve_len` arguments | **premise** T3 | Requests are at most `U/8` bytes, below `isize::MAX`, so `Vec` never raises its capacity-overflow panic here. Out-of-memory aborts are outside the model. A result may violate P-SIZE. That is allowed, since only C10 and C28 require it |
| B12 | `BitBlock` user impls | **premise** (excluded) | See §2 |
| B13 | `#[deprecated = "use BitVec::count() instead"]` on `BitSet::len` | **documentation observation** | `BitVec` 0.10.1 has no `count`. The intended replacement is presumably `BitSet::count`. This is not formal content |

## 8. Coverage ledger (intended status, not achievements)

| Public item | Intended status |
| --- | --- |
| `BitSet::{new, with_capacity, from_bit_vec, from_bytes}` (u32) | prove C1–C4 |
| `BitSet::{new_general, with_capacity_general, from_bit_vec_general, from_bytes_general}` | prove C1–C4 for each claimed `B` (state "u32 only" if so) |
| `capacity` | prove C8 (totality only; the capacity value is excluded under T2) |
| `reserve_len`, `reserve_len_exact` | prove C9 (functional part; the capacity effect is excluded under T2) |
| `into_bit_vec`, `get_ref`, `get_mut` | prove C5–C7 |
| `shrink_to_fit` | prove C10 (core algorithm) |
| `union_with`, `intersect_with`, `difference_with`, `symmetric_difference_with` | prove C11–C14 (core algorithm: `other_op`) |
| `count`, `len` (deprecated) | prove C15 (core algorithm) |
| `is_empty`, `make_empty`, `reset`, `clear` (deprecated) | prove C16–C18 |
| `contains`, `insert`, `remove`, `truncate` | prove C19, C23–C25, including the C23c panic |
| `is_disjoint`, `is_subset`, `is_superset` | prove C20–C22 (`is_subset` is a core algorithm) |
| `iter`, `union`, `intersection`, `difference`, `symmetric_difference`, `IntoIterator for &BitSet` | prove C26 |
| `Iterator::{next, size_hint, count}` for `Iter`, `Union`, `Intersection`, `Difference`, `SymmetricDifference` | prove C27–C29 (core algorithm: `BlockIter`, `TwoBitPositions`) |
| `Clone` for the five iterator types | prove C30 |
| `Clone` (`clone`, `clone_from`) and `Default` for `BitSet` | prove C31, C32 and C1 |
| `FromIterator<usize>`, `Extend<usize>` | prove C33 (for a named iterator type or under the list premise) |
| `PartialEq`/`Eq`, `PartialOrd`/`Ord` | prove C34–C36, including the order laws |
| `Debug`, `Display` | exclude (formatter output is outside the model) |
| `Hash` | exclude (hasher state is outside the model) |
| serde, borsh and miniserde derives | exclude (serialization frameworks; features off; native tests only) |
| `BitBlock` re-export | exclude as an API (it is a dependency trait). Facts about bit-vec's impls are derived, per D |
| Provided `Iterator`/`PartialOrd` methods (`nth`, `lt`, `ne`, …) | exclude (std code) |

## Change log

- **2026-12-14, primary (proof implementer), before any proof work.** Recorded
  after extraction probing. The contracts C1–C36 are unchanged except where
  stated, and no contract's statement is weakened. Item 1 does narrow the trust
  boundary of §1.1.
  1. **Premise T5 added; the trust boundary is narrowed, and D is not met for
     the `u32` `BitBlock` impl.** The contracts' statements are unchanged, but the
     `BitBlock` impl for `u32`, which §1.1 lists under D, is now an assumption
     rather than a derived fact. The pinned Aeneas library has no models
     for the by-value `core::ops` impls of `u32` (`Add`, `Sub`, `Rem`, `Not`,
     `BitAnd`, `BitOr`, `BitXor`, `Shl<usize>`, `Shr<usize>`, `BitOrAssign`) or
     for `u32::count_ones`, so extracting bit-vec's `impl BitBlock for u32`
     emits axioms, which T4 forbids. Theorems therefore quantify over every
     `BitBlock<u32>` instance satisfying `LawfulU32` (Model.lean): bits 32,
     bytes 4, zero 0, one 1, operators with Rust's debug overflow/shift panics,
     `count_ones` = population count, `from_byte` = zero extension, `Clone` =
     identity. That bit-vec's u32 impl satisfies these laws is trusted, not
     derived. Coverage is "B = u32 only" for every generic row.
  2. **Release bodies that do not extract.** bit-set's iterator code and most
     bit-vec bodies it calls use std iterator adaptors (`Blocks`' `Iterator`
     impl with `size_hint`, `Iterator::all`, `repeat_n`/`extend`, `zip`, `fold`,
     `Chain`/`Enumerate`, …) whose generated Lean does not type-check against
     the pinned library, and `TwoBitPositions` stores a `fn(B, B) -> B` pointer
     (unsupported). The contracts that depend on these bodies are proved on a
     disclosed add-only rewrite (`aeneas/profiles/adapted`, `src/adapted.rs`).
     Correspondence of those bodies to the release is checked natively
     (differential test), not formally; it is tracked separately in results.
     Release bodies that extract unchanged (`contains`, `remove`, `new`,
     `new_general`, `Default`, `from_bit_vec(_general)`, `with_capacity_general`,
     `into_bit_vec`, `get_ref`, `get_mut`, `Clone::clone`) are proved in the
     `default` profile.
  3. **u32-only wrappers.** `with_capacity` and `from_bytes` (the `BitSet<u32>`
     impl) call bit-vec's u32 constructors and thus need the u32 instance; they
     stay unproved. Their `_general` forms are proved for B = u32.
  4. **C8/C9 (`capacity`, `reserve_len(_exact)`).** bit-vec's `reserve` branches
     on `Vec::capacity`, which the Aeneas `Vec` model lacks (T2); even the
     functional part cannot be stated over an extracted body. Excluded.
  5. **C33** is stated for a finite slice of values (`extend_adapted(&[usize])`),
     the named-iterator form allowed by C33.
  6. **C26–C30** are stated through representation predicates (`IterR`, `TwoR`,
     `InterR` in Model.lean): constructors establish the representation of
     `enum S`, `next` pops its head (or returns `None` on `[]`, again forever),
     `count` returns its length, clones are identical states. This covers all
     reachable states. C28's premise P-SIZE is used in its state form
     `IterSize`, with separate theorems deriving it from P-SIZE on the inputs
     and preserving it under `next`.
- **2026-12-14, primary, during proof work (C29 statement gap).** The proof
  implementer showed that `iter_count_spec`/`two_count_spec` were false as first
  stated: `IterRepr` bounded each remaining element only by `x ≤ usize::MAX`,
  which admits unreachable states that yield `usize::MAX + 1` values, so the
  count overflows. Reachable states yield elements below `nbits ≤ usize::MAX`.
  The representation predicate now requires `x < usize::MAX` (Model.lean
  `IterRepr`). The constructor theorems must establish this stronger bound;
  `next`, `count`, `size_hint` and `clone` assume it. The composed contract
  over reachable states (C27–C30) is unchanged, and no premise is added to
  any public API.
- **2026-12-14, primary, during proof work (Formatter axiom).** bit-vec's
  `BitVec::set` asserts with a formatted message (`{:?}` of `i` and `nbits`).
  The generated message construction reaches the Aeneas library declaration
  `axiom core.fmt.Formatter : Type`, which T4 and the audit forbid. So the
  release-body theorem for `remove` (C24) is not claimed. The adapted profile
  adds `set_adapted`, with the same panic condition and a constant message, and
  uses it in `insert_adapted` and `remove_adapted`. C23 and C24 are unchanged.

---
Frozen 2026-12-14. Any later change requires a change-log entry with its rationale, and must not weaken a contract.
