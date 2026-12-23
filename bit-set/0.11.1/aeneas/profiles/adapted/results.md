# bit-set 0.11.1 verification results — profile `adapted`

## Local replay on 2026-12-23

The isolated offline run `adapted-djjd14vc` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 51 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
This audit covers adapted code and supporting lemmas. Formal equivalence to the release is outside this result.
The local receipt is `.work/runs/adapted-djjd14vc/result.json`
(SHA-256 `a80c54393d869562be5167c089c69828d5210f92b149621d49220068ee40c129`).

## Earlier evidence

Managed run `.work/runs/adapted-8d_dg59x` passed on `aarch64-apple-darwin`
(2026-12-15). It derived `.work/adapted` from the locked release plus
`patches/cargo-workspace.patch` and `patches/adapted.patch` and checked every
resulting file hash (`scripts/prepare-source.py --check`, before and after).
It regenerated the model byte for byte, ran the standard Lake build, audited
51 named theorems (49 contract theorems, the statement-check anchor and the
`LawfulU32` satisfiability theorem) and
found identical input fingerprints before and after the run. The command was
`PATH=/opt/homebrew/opt/rustup/bin:$PATH bash scripts/verify.sh --offline --profile adapted`.
The evidence archive is local-only, SHA-256 `86d905081dea99c6…` (see
[evidence/](evidence/)).

**Scope.** These theorems are about the add-only adapted bodies in
`src/adapted.rs` together with the release bodies they call unchanged:
`BitSet::contains`, `BitSet::default`, `util::blocks_for_bits`, and
`BitVec::{len, get, Index, storage, storage_mut, set_len, clone,
with_capacity_general, default}`. They are not theorems about the release
APIs. The adapted bodies replace std iterator adaptors with index loops. They
replace `TwoBitPositions`' `fn(B, B) -> B` pointer with an `OpAdapted` enum,
copy bit-vec's private helpers and the iterator-based bit-vec bodies (`grow`,
`fill`, `none`, `truncate`, `remove_all`, `from_bytes_general`), and copy
`BitVec::set` with a constant assert message. `Extend`/`FromIterator` take a
slice. Correspondence to the release rests on source review and the native
differential test `tests/adapted_differential.rs`. That test compares each
adapted function with its release counterpart on pseudo-random and edge-case
sets for u8, u32 and u64 blocks, in debug and release builds (7 tests passed in each mode in this run). It also compares the `usize::MAX` panic paths of
`insert`, `extend` and `from_iter`, and the `next`/`size_hint`/`count`/`Clone`
behaviour of all five iterator types at partially consumed states. This is not a formal equivalence proof.

All theorems are for B = u32 under `LawfulU32` (T5), with `Valid` inputs (T1).
`StatementCheck.lean` checks that each audited name proves exactly its
statement in `proofs/Specs.lean`.

| Contract | Theorems (`BitSetProofs.*`) | Module |
| --- | --- | --- |
| C4 `from_bytes_general` (MSB-first bytes; panic iff `8·len` overflows) | `from_bytes_general`, `from_bytes_general_overflow` | Proofs.Bytes |
| C10 `shrink_to_fit` (`nbits' = 32·(⌊max/32⌋+1)` or 0) | `shrink_to_fit` | Proofs.Bytes |
| C11–C14 in-place set operations (core `other_op` loop, `debug_assert!` discharged; `nbits' = max`) | `union_with`, `intersect_with`, `difference_with`, `symmetric_difference_with` | Proofs.SetOps |
| C15–C18 `count`, `len`, `is_empty`, `make_empty`, `clear`, `reset` | same names | Proofs.Mutation |
| C19 `contains`, C24 `remove` | `contains`, `remove` | Proofs.Mutation |
| C20–C22 `is_disjoint`, `is_subset`, `is_superset` | same names | Proofs.Order / Proofs.SetOps |
| C23 `insert` (present / absent with `value < usize::MAX` / panics at `usize::MAX`) | `insert_present`, `insert_absent`, `insert_max` | Proofs.Mutation |
| C25 `truncate` | `truncate` | Proofs.Mutation |
| C26 iterator constructors (`iter`, `union`, `intersection`, `difference`, `symmetric_difference`) | same names | Proofs.Iter |
| C27 `next` (yields the increasing enumeration, then `None` forever) | `iter_next`, `two_next`, `intersection_next` | Proofs.Iter |
| C28 `size_hint` bounds (premise P-SIZE in state form; reachability lemmas) | `iter_size_hint`, `two_size_hint`, `intersection_size_hint`, `iter_size_reachable`, `two_size_reachable` | Proofs.Iter |
| C29 `count` | `iter_count`, `two_count`, `intersection_count` | Proofs.Iter |
| C30 `Clone` of iterators | `iter_clone`, `two_clone`, `intersection_clone` | Proofs.Iter |
| C32 `clone_from`; C33 `extend`/`from_iter` (slice) | `clone_from`, `extend`, `extend_max`, `from_iter` | Proofs.SetOps |
| C34–C36 `eq`, `cmp`, `partial_cmp`, order laws | `eq`, `cmp`, `partial_cmp`, `cmp_laws` | Proofs.Order |

No public API is mapped in this profile's `proofs.toml`. Specification changes
made during proof work are in the specification's change log: T5 (which narrows
the trust boundary); the adapted split; the strict element bound in `IterRepr`,
after the proof implementer showed that the first `count` statements admitted
unreachable states; and `set_adapted`, which avoids the Aeneas library
`Formatter` type axiom.
