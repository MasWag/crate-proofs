# bit-vec 0.10.2 public API inventory (all tools)

Status keys:

- **D**: proved with Aeneas on the unchanged release body (`default` profile).
- **S**: proved on unchanged release bodies in local supplements using the linked standard-library models and premises.
- **I**: proved with Aeneas on the unchanged release body (`iter` profile).
- **A**: proved with Aeneas on a disclosed add-only rewrite (`adapted` profile). This is
  not a proof of the release body. Correspondence rests on review and native
  differential tests.
- **C**: proved with Creusot on the release body, in an annotation-only copy
  ([`../../../creusot`](../../../creusot/api-inventory.md)). Creusot proves absence of
  panics and the stated postconditions (partial correctness; termination is not claimed).
- For the derived `Iter` `Clone`, **A** means a hand-written copy of the derive expansion.
- **unproved**: in scope, no accepted theorem; the reason is given.
- **excluded**: outside what the pinned tools can express, or outside the model; the reason is given.
- **finding**: behaviour contradicts the intended contract (native evidence).

This inventory supersedes the profile placement in section 4.2 of the
[specification](specification.md).

All Aeneas theorems assume the `LawfulBlock` premise on `B: BitBlock`, and most also
assume `Valid` inputs. The premise is satisfiable: see `lawfulBlock_satisfiable`.
Creusot independently checks `bits`/`one`/`zero` of the crate's Rust primitive impls;
this corroborates, but is not a checked link to, the Aeneas `LawfulBlock` premise. The theorem names are in [`theorems.json`](theorems.json),
[`../iter/theorems.json`](../iter/theorems.json) and
[`../adapted/theorems.json`](../adapted/theorems.json); the Creusot claims are in
[`../../../creusot/targets.json`](../../../creusot/targets.json).

## `impl BitVec<u32>`

| API | Tool → status |
| --- | --- |
| `new`, `with_capacity` | **C**: empty result, no panic for every capacity (`with_capacity` relies on the proved `u32` width). Aeneas excluded: the `u32` `BitBlock` instance extracts only with operator axioms. |
| `from_elem`, `from_bytes`, `from_fn` | unproved. Aeneas: the `u32` instance needs axioms. Creusot: blocked, because these call generic operator code without specifications. Each is a one-line delegation to the `_general` function, which is proved in Aeneas for every lawful `B`. |

## `impl<B: BitBlock> BitVec<B>`

| API | Tool → status |
| --- | --- |
| `new_general` | **D** `api_new_general`; **C** (empty result) |
| `with_capacity_general` | **D** `api_with_capacity_general` (contents only); **C** (empty result; no panic provided `B::bits()` meets the trait contract `>= 8`, multiple of 8, which is checked only for the five primitive impls) |
| `from_elem_general` | **D** `api_from_elem_general` |
| `from_bytes_general` | **A** `api_from_bytes_general_adapted` (failure when `8 * bytes.len()` overflows; the adapted body uses a loop for `util::reverse_bits`, proved separately as `api_reverse_bits_adapted`). Creusot: blocked, because reading the `REVERSE_TABLE` static causes an internal compiler error (ICE). |
| `from_fn_general` | **S** [sequential callback results, failures and divergence](../../access/README.md). **A** `api_from_fn_general_adapted`. |
| `blocks`, `storage` | **D** `api_blocks`, `api_storage`; **C** (storage view / iterator over exactly the storage) |
| `storage_mut`, `set_len` (unsafe) | excluded: unsafe raw-state mutators |
| `get` | **D** `api_get` |
| `get_unchecked` (unsafe) | **S** [index bounds and conditional read](../../access/README.md). The bit value requires `InBoundsRead` for the opaque slice operation. |
| `get_mut`, `get_unchecked_mut`, `iter_mut` | excluded: `Rc<RefCell<&mut BitVec>>`; neither tool has a `RefCell` model |
| `set` | **S** [replacement and out-of-range panic](../../access/README.md). **A** `api_set_adapted`. |
| `set_all`, `negate`, `fill`, `clear` | **S** [release loops and writeback](../../wordops/README.md). Also **A**. |
| `truncate`, `pop` | **S** [prefix, last bit and validity](../../shorten/README.md) with explicit vector models. Also **A**. |
| `remove_all` | **A** `api_remove_all_adapted`; **C** on the release body (`nbits == 0`, empty storage) |
| `union`, `intersect`, `or`, `and`, `difference`, `xor`, `nand`, `nor`, `xnor` | **A** `api_*_adapted` (result bits, "changed" flag, length-mismatch failure) |
| `none`, `any`, `all` | **S** [none_release, any_release, all_release](../../predicates/README.md). **A** `api_none_adapted`, `api_any_adapted`, `api_all_adapted`. |
| `eq_vec` | **A** `api_eq_vec_adapted`. [Release extraction blocker](../../range/README.md#remaining-comparison-gap). |
| `count_ones` | **S** `ones`. **A** `api_count_ones_adapted` |
| `count_zeros` | **S** `zeros` proves the exact result or checked overflow according to whether the false count plus padding fits. **A** `api_count_zeros_adapted`, with the contract weakened by a size premise `len + w ≤ 2^64` (spec change, adapted Addendum 3). Violating it needs about 2 EiB of storage. |
| `grow`, `insert`, `append`, `split_off` | **S** [release edits](../../mutation/README.md), including out-of-range indices and checked length overflow where applicable. Also **A**. |
| `remove` | **A** `api_remove_adapted`, including failure for an index at or past the end. [Release writeback blocker](../../edits/README.md). |
| `to_bytes` | **S** [release byte order and padding](../../edits/README.md) for every valid length. **A** assumes `len + 7 ≤ usize::MAX`. |
| `iter` | **I** `api_iter` (including the full drain) |
| `push` | **S** [append and overflow panic](../../access/README.md). **A** `api_push_adapted`. |
| `len`, `is_empty` | **D** `api_len`, `api_is_empty`; **C** |
| `capacity` | **C** lower bound of eight times the stored block count, capped at `usize::MAX` |
| `shrink_to_fit` | **C** preserves bit length and stored blocks |
| `reserve`, `reserve_exact` | **C** preserve bit length and stored blocks if the requested length fits and allowed block widths agree. All five primitive width contracts imply agreement. The proof leaves actual allocation and capacity after reservation unspecified. |
| `push_within_capacity` | excluded. Aeneas lacks a capacity model and Creusot lacks generic bit operator semantics. |

## Trait impls on `BitVec<B>`

| API | Tool → status |
| --- | --- |
| `Default::default` | **D** `api_default`; **C** |
| `Clone::clone` | **D** `api_clone`. Creusot: blocked by the tool (via `ensure_invariant`, the body reaches `is_last_block_fixed`, whose generic `==` on `B` needs `B: DeepModel`; E0277) |
| `Clone::clone_from` | **A** `api_clone_from_adapted`. Creusot: blocked for the same `DeepModel` reason (`debug_assert!(source.is_last_block_fixed())`) |
| `PartialEq::eq`, `Ord::cmp`, `PartialOrd::partial_cmp` | **A** `api_eq_adapted`, `api_cmp_adapted`, `api_partial_cmp_adapted` |
| `Index<usize>::index` | **D** `api_index` (including the panic) |
| `IntoIterator for BitVec<B>` | **D** `api_into_iter` (including the full drain) |
| `IntoIterator for &BitVec<B>` | **S** [shared_iter](../../range/README.md) preserves the vector and returns its full bit sequence. |
| `FromIterator<bool>`, `Extend<bool>` | unproved/blocked. Aeneas: fails on the generic `IntoIterator` item. Creusot: the release signature lacks the `IteratorSpec` bound. |
| `Display`, `Debug`, `Hash` | excluded: formatter output and hashing are not modelled |
| serde / borsh / miniserde | excluded: serialization frameworks, features off during extraction |

## Iterator types

| API | Tool → status |
| --- | --- |
| `Iter: next`, `next_back` | **I** `api_iter_next`, `api_iter_next_back` |
| `Iter: nth`, `size_hint`, derived `Clone` | **S** [nth_iter, hint_iter, clone_iter](../../range/README.md). **A** `api_iter_nth_adapted`, `api_iter_size_hint_adapted`, `api_iter_clone_adapted`. |
| `Iter: ExactSizeIterator::len` (provided) | unproved: `core`'s provided default method, not crate code; not extracted |
| `IntoIter: next`, `next_back` | **D** `api_into_iter_next`, `api_into_iter_next_back` |
| `IntoIter: size_hint` / `ExactSizeIterator::len` | **finding** [BITVEC-001](../../../verification/findings/BITVEC-001.md) |
| `Blocks: next` | **S** `blocks_next_eq` returns the head and leaves the tail. **A** `api_blocks_next_adapted`. **C** on the release body with the front consumption contract below. |
| `Blocks: next_back` | **C**. For both directions, `None` implies the input is empty. A successful call consumes one reference from the specified end. The return value satisfies the generic clone postcondition for that element, which does not establish value equality. |
| `Blocks: size_hint` | **S** `hint` using the slice size hint model. **C** exact remaining length in both bounds. The checked iterator laws track counts. |
| `Blocks: derived Clone` | unproved. The Aeneas library lacks a slice iterator clone model and Creusot has no semantic contract on the derived clone. |
| `IterMut`, `MutBorrowedBit` | excluded: `Rc<RefCell<&mut _>>` |

## Other public items

| API | Tool → status |
| --- | --- |
| `BitBlock` for `u8`, `u16`, `u32`, `u64`, `usize`: `bits`, `one`, `zero` | **C**: exact values. The trait-level `bits() >= 8`, multiple of 8, is checked as a refinement. |
| `BitBlock` primitive `count_ones`, `count_zeros` | **C** [population supplement](../../../creusot/population/publication/README.md) checks the ten wrappers against trusted integer count contracts. |
| `BitBlock::bytes` default | **C** one eighth of an allowed width, positive |
| `BitBlock` primitive `from_byte` | **C** numeric identity for all five implementations including widening to `u16`, `u32`, `u64` and `usize`. |
| primitive operator semantics (`!`, `&`, `\|`, `^`, `<<`, `>>`, `-`) used by `LawfulBlock` | trusted as the `LawfulBlock` premise; not modelled for the primitive impls by either tool here |
| `DeserializeError` (`Display`, `Error`, `Debug`) | excluded: formatting / `dyn Error` |

## Counts

- [Joint mutation replay](../../mutation/README.md) audits 11 public theorems including the two shortening results below. Overlapping runs are counted separately.

- Local supplements audit theorem roots separately, including helpers. [Counts](../../counts/Audit.lean) checks four, [predicates](../../predicates/Audit.lean) seven, [access](../../access/Audit.lean) seven, [borrowed iteration](../../range/Audit.lean) four and [shortening](../../shorten/Audit.lean) two.
- Managed Aeneas audited theorems: 61. Default 15 (14 API + the satisfiability witness); iter 5 (3 API + 2 helpers); adapted 41 (40 API + the `reverse_bits` helper).
- Creusot population supplement adds 22 modules with 59 roots.
- Original Creusot profile: 62 claimed modules (38 public method bodies, 15 trait refinements, six laws and three helpers), all closed. The previous 32-module inventory predates the local expansion. Run totals (roots, closed roots, open unclaimed modules) are in [`../../../creusot/results.md`](../../../creusot/results.md).
- Refutations of stated contracts: none. One native finding.
