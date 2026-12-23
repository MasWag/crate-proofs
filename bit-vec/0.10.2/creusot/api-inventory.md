# Creusot coverage for bit-vec 0.10.2

The crate-wide per-method table (all tools) is
[`../aeneas/profiles/default/api-inventory.md`](../aeneas/profiles/default/api-inventory.md).
This page lists what the Creusot profile verifies on the annotation-only copy of the
release `lib.rs`, and why the remaining Creusot targets are blocked. Claimed modules
are exactly the `claimed` list in [`targets.json`](targets.json).

## Claimed (release bodies, annotation-only copy)

Creusot proves absence of panics and the postconditions (partial correctness; no
`check(terminates)`).

| API | Contract (see [specification.md](specification.md)) |
| --- | --- |
| `BitBlock::bits` (trait declaration) | the trait declares `bits() >= 8` and a multiple of 8; the five primitive impls are proved to refine it (`bits__refines`). It is an added obligation on downstream impls and is not checked for them. |
| `impl BitBlock for u8/u16/u32/u64/usize`: `bits`, `one`, `zero` | `bits() == 8/16/32/64/64` (usize on the 64-bit target), `one() == 1`, `zero() == 0` |
| `impl Default for BitVec<B>`, `BitVec::new_general`, `BitVec::<u32>::new` | `nbits == 0`, empty storage, for every block type `B` |
| `BitVec::with_capacity_general(n)`, `BitVec::<u32>::with_capacity(n)` | `nbits == 0`, empty storage, no panic for every `n`, provided `B::bits()` meets the trait contract (proved for `u32` and the other primitives, assumed for downstream `B`). Capacity, allocation failure and `Vec::with_capacity`'s capacity-overflow panic (> `isize::MAX` bytes, unreachable for primitive `B`: at most `n/8 + 8` bytes) are not modelled. |
| `BitVec::len`, `is_empty`, `storage`, `blocks`, `remove_all` (round 4) | `len == nbits`; `is_empty == (nbits == 0)`; `storage()` views the whole block vector; `blocks()` iterates over exactly the storage; `remove_all` leaves `nbits == 0` and empty storage |
| `BitBlock::bytes` default body | positive result equal to one eighth of an allowed width. An override must meet this contract. No downstream override was checked. |
| `BitBlock::from_byte` on all five primitives | preserves the numeric value of the byte, including all four widenings |
| `capacity` | at least the stored block count times an allowed width (at least eight bits), capped at `usize::MAX` |
| `shrink_to_fit` | preserves bit length and stored blocks |
| `reserve`, `reserve_exact` | preserve bit length and stored blocks if `nbits + additional` fits and all allowed block widths agree. The checked lemma `primitive_widths_stable` establishes agreement for all five primitives. Physical allocation and actual capacity after reservation are outside these claims. |
| `Blocks::size_hint` | exact remaining length in both bounds. The six checked iterator laws and their refinements model the number consumed. |
| `Blocks::next`, `Blocks::next_back` | `None` implies empty input. For `Some(v)` the input reference sequence loses exactly the front or back element `x`, respectively, with `B::clone.postcondition((x,), v)`. This does not establish value identity for generic `Clone`. |
| private `blocks_for_bits`, `storage_len_matches_nbits` | no panic under the width contract. For stable widths, rounded-up block count and equality of the storage length with that count. |

## Generated but not claimed

| Module | State |
| --- | --- |
| primitive `count_ones`, `count_zeros`, trait default `count_zeros` | open: creusot-std 0.14 has no specification of `uN::count_ones`/`count_zeros` (the uncontracted call cannot be discharged) |
| derived `Clone` for `Iter`, `Blocks`; `DeserializeError` `Display`/`Debug`/`simple_description` | closed, no semantic contract (the creusot-std `Clone` trait has no postcondition) |

## Hidden from the Creusot build (`#[cfg(not(creusot))]`, not verified)

| Items | Reason |
| --- | --- |
| `get`, `get_unchecked`, `Index`, `set`, `set_all`, `negate`, `fill`, `push`, `pop`, `truncate`, `grow`, `insert`, `remove`, `append`, `split_off`, `all`, `none`, `any`, `count_ones`, `count_zeros`, `eq_vec`, the binary operations (`union` … `xnor`), `from_elem_general`, `from_fn_general`, `mask_for_bits`, `fix_last_block` | generic `==`/`!=` on `B` requires `B: DeepModel`, which `BitBlock` does not declare (compile error), and the generic operator traits (`Shl`, `BitAnd`, …) carry no specification, so bit-level contracts are not expressible without changing the public trait |
| `Clone::clone`, `Clone::clone_from` for `BitVec` (and the private `ensure_invariant`, `is_last_block_fixed`, `last_block_with_mask`) | tool blocker (specification Addendum 2): both bodies reach `is_last_block_fixed`, whose generic `==` on `B` needs `B: DeepModel`. Creusot rejects this with E0277 during type checking, so `#[trusted]` cannot work around it. Fixing it would need a bound on the public `BitBlock` trait. |
| `iter` | specified (specification §5) but not annotated: its result type `Iter` would need `IteratorSpec`, whose `next` refinement needs the hidden generic `get` |
| `storage_mut`, `set_len` (unsafe) | raw-state mutators; excluded as in the Aeneas inventory |
| `push_within_capacity` | calls hidden generic code |
| `BitVec::<u32>::from_elem`, `from_bytes`, `from_fn`; `from_bytes_general`, `to_bytes`, `mod util` | call the hidden generic code; `util::REVERSE_TABLE` (a `static` array read) triggers a Creusot 0.14 internal compiler error (`translation/constant.rs:78: expected memory, got Static`) |
| `Iterator`/`DoubleEndedIterator`/`ExactSizeIterator` impls of `Iter`, `IterMut`, `IntoIter`; `IntoIterator` for `BitVec` and `&BitVec` | creusot-std requires `IteratorSpec`/`DoubleEndedIteratorSpec` for every `Iterator` impl; the refinement of `next` needs the hidden generic `get` semantics |
| `FromIterator<bool>`, `Extend<bool>` | the release signatures lack the `IteratorSpec` bound creusot-std requires, and the bodies call `reserve`/`push` |
| `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Hash`, `Display`, `Debug` for `BitVec` | need `DeepModel` for `BitVec<B>`/`B`; formatting and hashing are out of scope |
| `get_mut`, `get_unchecked_mut`, `iter_mut`, `IterMut`, `MutBorrowedBit` (`Deref`, `DerefMut`, `Drop`) | `Rc<RefCell<&mut BitVec<B>>>`: no `RefCell` model; `Deref`/`DerefMut` must be ghost-checkable |
