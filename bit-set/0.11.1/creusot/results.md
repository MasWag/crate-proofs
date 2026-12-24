# Results — bit-set 0.11.1 Creusot profile

Post-run status page (not fingerprinted by `scripts/verify.py`).

## Release profile with debug assertions disabled

Run `python3.11 scripts/verify.py --release` in the pinned environment.
The [release replay](evidence/release-summary.json) `run-9hdowe5j` passed
290 of 290 roots in all 120 selected modules. Why3find ran without a cache.
Both proof JSON and Why3 session XML matched the inventory. Vendored
correspondence and before/after fingerprints passed. Native differential
tests separately passed three of three in each mode.

The staged release copy replaces exactly the two `clone_from` validity
preconditions with `ensures(resolve(*self))`. The existing postconditions
still require the source length and storage to be copied exactly.
The new postcondition proves that the previous destination value is resolved,
which the standard `Clone` contract requires. Exporting this fact from
`BitVec` lets `BitSet` prove it without exposing private storage. The
release build leaves the source padding assertion inactive, so the proofs
cover arbitrary sources. Copying an invalid representation does not repair it.
Neither executable Rust nor the trusted models changed. This result covers
the selected u32 profile with the existing adaptations. It does not expand
report 81 or discharge the debug-mode obligations below.

## Debug profile

| Field | Value |
| --- | --- |
| Run | `run-1za3itkj`, superseding `run-hpay5hhp` |
| Status | `proved-with-recorded-open-modules` |
| Required selection | 118 modules, all 286 roots closed in both proof JSON and Why3 XML |
| Full inventory | 288 closed of 290 roots across 120 modules |
| Compile / required proof / open probe exits | 0 / 0 / 1 |
| Prover cache | disabled, Z3 and Alt-Ergo, 20 s configuration for required goals |
| Inputs unchanged before/after | yes |
| Vendored-body correspondence | `scripts/vendor.py check` passed |
| Native differential tests | 3 passed in each of debug and release, Rust 1.94.1 |
| Evidence | [Summary](evidence/summary.json) and [local archive metadata](evidence/archive.json) |
| Correctness | Partial correctness under the [stated assumptions](assumptions.md) |

Run `python3.11 scripts/verify.py --quick-open` in the pinned Creusot environment.
The flag leaves the required proof configuration unchanged. It uses
`--time 1 --depth 2 -H 2` only for the two explicitly open modules and
stores their output separately in `open.log`. The default command keeps the
20 s configuration for all modules.

The [previous run](evidence/run-hpay5hhp/summary.json) left byte construction
and two trait refinements open. The new proof closes all 20 roots of
`BitVec::from_bytes_general` and eight auxiliary roots. The private `packed`
predicate describes each partially filled word. A byte-step lemma combines
zero extension, byte reversal and shifted OR. Separate indexing lemmas recover
the input bits and prove every unused bit is zero, including a partial last
word. The original precondition and both postconditions are unchanged.
The proof uses the existing A5 adaptation and S5 model. No executable change
or additional trusted model was needed.

[Report 81](https://proofs.rs/report/81) retains its original 24 modules.
The [standalone recording-crate run](evidence/publication-scoped-summary.json)
closed 245 roots across 104 modules under the earlier scope. Neither selection
includes C4 or either `clone_from` body. The [recording instructions](publication/README.md)
describe how the earlier inputs are checked.

## Per-method status (B = u32 only)

"Proved (release body, annotated copy)": the release body at `B = u32` (A1) with only
annotation lines, verified by the checker. "Proved (adapted)": the body carries
an adaptation from `correspondence.md`.

| API (frozen C) | Status |
| --- | --- |
| `new`, `new_general`, `Default::default` (C1) | proved (release body, annotated copy; impl header A1); `default` trait refinement closed |
| `with_capacity`, `with_capacity_general` (C2) | proved (release body) — via `BitVec::from_elem(_general)`, `fix_last_block`, `const_bits_lemma` (all closed) |
| `from_bit_vec`, `from_bit_vec_general` (C3) | proved (release body) |
| `from_bytes`, `from_bytes_general` (C4) | proved for the annotated release wrappers and constructor with adapted helper `reverse_bits` (A5, S5). Domain restricted by `requires 8·len <= usize::MAX` (§4.1 of specification.md) |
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
| `Clone::clone_from` (C32) | **body proved** under `requires other.valid()` (T1), including the last-block check. Trait refinement proved in release mode, open in debug mode (T1 precondition vs. precondition-free trait contract) |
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
both crates), `mask_for_bits`, `from_bytes(_general)`, `from_elem(_general)`, `new_general`,
`with_capacity_general`, `blocks`, `storage`, `storage_mut`,
`last_block(_mut)_with_mask`, `fix_last_block`, `storage_len_matches_nbits`,
`ensure_invariant`, `get`, `set`, `Index::index`, `truncate`,
`reserve(_exact)`, `capacity`, `grow` (validity for both values,
elements for `value == false`), `len`, `set_len`, `fill`, `shrink_to_fit`,
`remove_all`, `Default`, `Clone::clone`, `Clone::clone_from` (body given a valid source), `Blocks` (`IteratorSpec` laws, `next`,
`size_hint`, `Clone`, refinements), `util::reverse_bits` (adapted A5),
`pop_prefix`, `const_bits_lemma`.

## Debug profile open modules (2 modules)

| Module | Reason | Dependents |
| --- | --- | --- |
| `bit_vec/impl_Clone_for_BitVec_u32/clone_from__refines` | impl needs `requires source.valid()` (release `debug_assert!`), trait contract has none | generic callers of `Clone::clone_from` |
| `set/impl_Clone_for_BitSet_u32/clone_from__refines` | same, `requires other.valid()` | generic callers |

## Std-model ledger used by closed goals

S1 `u32::count_ones`, S2 `u32::count_zeros`, S3 `u8::count_ones/count_zeros`,
S4 `Vec::truncate`, S5 `u8::reverse_bits` (C4 byte construction) — exact contracts in `assumptions.md`; plus the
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
