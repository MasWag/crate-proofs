# Results — bit-set 0.11.1 Creusot profile

Post-run status page (not fingerprinted by `scripts/verify.py`).

## Latest run

| Field | Value |
| --- | --- |
| Run | `run-hpay5hhp`, superseding `run-8_99ujn6` |
| Status | `proved-with-recorded-open-modules` |
| Required selection | 109 modules, all 258 roots closed in both proof JSON and Why3 XML |
| Full inventory | 279 closed of 282 roots across 112 modules |
| Compile / required proof / open probe exits | 0 / 0 / 1 |
| Prover cache | disabled, Z3 and Alt-Ergo, 20 s configuration for required goals |
| Inputs unchanged before/after | yes |
| Vendored-body correspondence | `scripts/vendor.py check` passed |
| Native differential tests | 3 passed in each of debug and release, Rust 1.94.1 |
| Evidence | [Summary](evidence/summary.json) and [local archive metadata](evidence/archive.json) |
| Correctness | Partial correctness under the [stated assumptions](assumptions.md) |

Run `python3.11 scripts/verify.py --quick-open` in the pinned Creusot environment.
The flag leaves the required proof configuration unchanged. It uses
`--time 1 --depth 2 -H 2` only for the three explicitly open modules and
stores their output separately in `open.log`. The default command keeps the
20 s configuration for all modules.

The [previous run](evidence/run-8_99ujn6/summary.json) left six roots open.
The current proof checks the finite expansion of the 32 zero bits, recovers
the quantified condition, and connects it to the masked last block. Two
pointwise lemmas connect global padding positions with last-block bits.
These checks close `zero_bits_lemma`, `padding_lemma` and
`is_last_block_fixed`. All previously required modules remain closed.
The new inventory also includes the previously unlisted byte arithmetic
helpers. All executable adaptations remain those listed in
[correspondence.md](correspondence.md).

The [recording selection](publication/record.py) excludes the three open
modules, three byte-construction wrappers and both `clone_from` bodies.
The [standalone recording-crate run](evidence/publication-scoped-summary.json) closed all 245 roots across its 104 modules. Public API mapping is separate.

## Per-method status (B = u32 only)

"Proved (release body, annotated copy)": the release body at `B = u32` (A1) with only
annotation lines, verified by the checker. "Proved (adapted)": the body carries
an adaptation from `correspondence.md`. "Conditional": the body is closed but
relies on the contract of an open helper.

| API (frozen C) | Status |
| --- | --- |
| `new`, `new_general`, `Default::default` (C1) | proved (release body, annotated copy; impl header A1); `default` trait refinement closed |
| `with_capacity`, `with_capacity_general` (C2) | proved (release body) — via `BitVec::from_elem(_general)`, `fix_last_block`, `const_bits_lemma` (all closed) |
| `from_bit_vec`, `from_bit_vec_general` (C3) | proved (release body) |
| `from_bytes`, `from_bytes_general` (C4) | **conditional**: wrappers closed, but `BitVec::from_bytes_general` (adapted A5: `reverse_bits` via `u8::reverse_bits`, S5) is open (19/20 roots; nested byte-loop invariants and postconditions). Domain restricted by `requires 8·len <= usize::MAX` (§4.1 of specification.md) |
| `into_bit_vec`, `get_ref`, `get_mut` (C5–C7) | proved (release body) |
| `capacity` (C8) | proved (release body); claim `capacity >= nbits` (from creusot-std `Vec::capacity >= len`) |
| `reserve_len`, `reserve_len_exact` (C9) | proved (release body): `nbits` and storage unchanged for every `len`; capacity growth not claimed (T2) |
| `make_empty`, `clear` (C17) | proved (release body) — via `BitVec::fill` (closed) |
| `reset` (C18) | proved (release body) |
| `contains` (C19) | proved (release body), every `v` |
| `insert` (C23 a, b) | proved (adapted: `BitVec::grow` uses A2 `repeat(..).take(..)`); C23c panic not provable in Creusot → `requires v < usize::MAX` |
| `remove` (C24) | **proved (release body, annotated copy)**, including bit-vec `set` with its formatted `assert!` (the Aeneas Formatter blocker does not arise) |
| `truncate` (C25) | proved (release body); `Vec::truncate` is std model S4 |
| `Clone::clone` (C31) | proved (release body); trait refinement closed |
| `Clone::clone_from` (C32) | **body proved** under `requires other.valid()` (T1), including the last-block check. Trait refinement open (T1 precondition vs. precondition-free trait contract) |
| `BitBlock for u32` (T5): `bits`, `bytes`, `from_byte`, `count_ones`, `count_zeros`, `zero`, `one`, law `bits_l` | proved, refinements closed; `count_ones`/`count_zeros` values rest on S1/S2 |
| `shrink_to_fit` (C10) | blocked (K6) — not compiled under Creusot |
| `union_with`, `intersect_with`, `difference_with`, `symmetric_difference_with`, `other_op` (C11–C14) | blocked / not attempted (K3) |
| `count`, `len` (C15) | blocked (K4) |
| `is_empty` (C16) | blocked (K5) |
| `is_disjoint` (C20) | blocked (K1) |
| `is_subset`, `is_superset` (C21, C22) | blocked (K5) |
| `iter`, `union`, `intersection`, `difference`, `symmetric_difference`, iterator `next`/`size_hint`/`count`/`Clone` (C26–C30) | blocked (K1, K2) |
| `FromIterator`, `Extend` (C33) | not attempted (K8) |
| `PartialEq`/`Eq`, `Ord`, `PartialOrd` (C34–C36) | blocked (K7) |
| `Debug`, `Display`, `Hash`, serde/borsh/miniserde | excluded (frozen §6); `Debug`/`Display`/`Hash` not compiled in the verification crate (`//~X`) |

Vendored bit-vec items closed in the run: `blocks_for_bits` (generic in `B`,
both crates), `mask_for_bits`, `from_elem(_general)`, `new_general`,
`with_capacity_general`, `blocks`, `storage`, `storage_mut`,
`last_block(_mut)_with_mask`, `fix_last_block`, `storage_len_matches_nbits`,
`ensure_invariant`, `get`, `set`, `Index::index`, `truncate`,
`reserve(_exact)`, `capacity`, `grow` (validity for both values,
elements for `value == false`), `len`, `set_len`, `fill`, `shrink_to_fit`,
`remove_all`, `Default`, `Clone::clone`, `Clone::clone_from` (body given a valid source), `Blocks` (`IteratorSpec` laws, `next`,
`size_hint`, `Clone`, refinements), `util::reverse_bits` (adapted A5),
`pop_prefix`, `const_bits_lemma`.

## Recorded open modules (3 modules)

| Module | Reason | Dependents |
| --- | --- | --- |
| `bit_vec/impl_BitVec_u32_1/from_bytes_general` | Nested byte-packing invariants and postconditions remain open | `BitVec::from_bytes`, `BitSet::from_bytes(_general)` (C4) |
| `bit_vec/impl_Clone_for_BitVec_u32/clone_from__refines` | impl needs `requires source.valid()` (release `debug_assert!`), trait contract has none | generic callers of `Clone::clone_from` |
| `set/impl_Clone_for_BitSet_u32/clone_from__refines` | same, `requires other.valid()` | generic callers |

## Std-model ledger used by closed goals

S1 `u32::count_ones`, S2 `u32::count_zeros`, S3 `u8::count_ones/count_zeros`,
S4 `Vec::truncate`, S5 `u8::reverse_bits` (only on the open
`from_bytes_general` path) — exact contracts in `assumptions.md`; plus the
creusot-std 0.14.0 specifications listed there.

## Blockers and remaining work

| ID | Item | Status / reason | What would close it |
| --- | --- | --- | --- |
| K1 | `TwoBitPositions` (all four set iterators `union`/`intersection`/`difference`/`symmetric_difference`, `is_disjoint`, C26–C30 for them) | Creusot 0.14 ICE in `validate/terminates.rs` ("Builtin impls of Clone should be limited to tuples and closures") on the derived `Clone` of the `fn(B, B) -> B` field; calling the field through a fn pointer has no contract mechanism in creusot-std 0.14 | a Creusot release supporting fn-pointer calls with contracts, or an adapted closure/enum dispatch (executable change, would need its own differential test) |
| K2 | `BlockIter` / `Iter` (`iter`, `IntoIterator for &BitSet`, `next`, `count`, `size_hint`) | The pending iterator proof in `src/iter.rs` is excluded. The release bound on `T` does not permit calls to `T::produces` (E0599). Generic `T: Iterator<Item = B>` needs an `IteratorSpec` for `BlockIter` relating `T::produces` to the set enumeration, plus the lowest-set-bit arithmetic (`(h & (!h + 1)) - 1`, `count_ones`) in bit-vector mode; `count` uses `Map`+`Iterator::sum` (no creusot-std spec) | `IteratorSpec` for `BlockIter<Blocks>`, BV lemmas for the trailing-zero identity, a ledgered `Iterator::sum` model |
| K3 | `other_op` and `union_with`/`intersect_with`/`difference_with`/`symmetric_difference_with` (C11–C14) | not attempted in this budget: needs a contract for `match_words` over `Chain<Enumerate<Blocks>, Skip<Take<Enumerate<Repeat>>>>` (all have creusot-std specs), a closure-generic `other_op` contract, and per-iteration validity through `storage_mut` | contract for `match_words.1` as the padded `(index, block)` sequence; loop invariant over `produced`; BV lemmas for `| & ^ &!` |
| K4 | `count`/`len` (C15) | `Iterator::fold` has no creusot-std contract (plus A3 dispatch) | a ledgered `fold` model or a proof through `IteratorSpec` of `Blocks` |
| K5 | `is_empty` (C16, via `BitVec::none`), `is_subset`/`is_superset` (C21/C22) | `Iterator::all` has no creusot-std contract; `is_subset` also needs `Zip`/`Skip` | a ledgered `Iterator::all` extern spec (small) |
| K6 | `shrink_to_fit` (C10) | `Iterator::take_while` and `Iterator::count` have no creusot-std contract | ledgered models of `take_while`/`count` |
| K7 | `PartialEq`/`Ord`/`PartialOrd` (C34–C36) | `Iterator::eq`/`Iterator::cmp` have no contract and creusot-std requires a `DeepModel` for `PartialEq`/`Ord` impls; they also iterate `Iter` (K2) | after K2: a `DeepModel` (sorted element sequence) and ledgered `eq`/`cmp` models |
| K8 | `FromIterator`/`Extend` (C33) | not attempted (budget); feasible in principle with a `for` loop over `I::IntoIter: IteratorSpec` and a precondition that every produced value is `< usize::MAX` | precondition over `produces` + loop invariant |
| K9 | `BitVec::get_mut`-style field exposure vs. type invariants | `BitSet::get_mut` is provable only because `BitSet` has no Creusot type invariant (T1 is an explicit precondition); with a type invariant (tried) `get_mut` fails its resolution goal | — (design choice recorded) |
| K10 | Generic block types (u8/u16/u64/usize) | out of scope: A1 fixes B = u32 | per-type instantiation of the same files |
