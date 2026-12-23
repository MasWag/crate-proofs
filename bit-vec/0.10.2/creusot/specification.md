# Creusot specification: bit-vec 0.10.2

This is a specification-design artefact. Proof implementation and review are separate
roles. The contracts are attached as annotations to a copy of the release `src/lib.rs`
(crates.io 0.10.2, default features `std`, target `aarch64-apple-darwin`). The copy changes
only annotations; any change to a release body must be disclosed in the correspondence
record.

The Creusot standard-library facts cited here were checked against a local creusot-std
checkout `v0.14.0-184-g1457ef3b0`. They must be re-confirmed against the pinned 0.14
creusot-std before inputs are frozen.

The Aeneas campaign (`../aeneas/`) proves the bit-level behaviour under its trusted
`LawfulBlock` premise. In Creusot the semantics of generic operator traits (`B: Shl`,
`BitAnd`, …) are opaque. This specification therefore covers only targets whose meaning
does not depend on those operators.

## Contracts

### 1. `trait BitBlock`, `fn bits() -> usize`

```rust
#[ensures(result@ >= 8 && result@ % 8 == 0)]
fn bits() -> usize;
```

The documentation says "How many bits it has", and `bytes()` defaults to `bits() / 8`, so
the width is a whole number of bytes and at least one byte.

`>= 8` is needed beyond `> 0`. `blocks_for_bits` calls `B::bits()` once in its test and
again in the else-branch division. `bits()` is a program function, not a logic function,
so the two results are not known to be equal. Only `w₂ ≥ 2` excludes overflow of
`bits / w₂ + 1`.

An upper bound such as `<= 64` is deliberately not stated. `BitBlock` is public and not
sealed, so a downstream implementation (for example for `u128`) is legitimate. Even the
stated bound is an added obligation on downstream implementations, which are outside this
verification.

### 2. Primitive implementations (`bit_block_impl!`)

Pearlite cannot evaluate `core::mem::size_of::<usize>() * 8`. The annotated copy therefore
adds a literal width argument to each macro tuple: `(u8, 8, 8)`, `(u16, 16, 16)`,
`(u32, 32, 32)`, `(u64, 64, 64)`, `(usize, core::mem::size_of::<usize>() * 8, 64)`. This
is an annotation-only change and must be disclosed.

| Method | Contract | Status |
|---|---|---|
| `bits()` | `#[ensures(result@ == $lbits)]` | Provable. For `usize`, `64` is valid only because the run targets a 64-bit pointer width, where creusot-std's `size_of_logic::<usize>()` is 8. The equivalent target-neutral form is `result@ == size_of_logic::<usize>() * 8`. |
| `from_byte(byte)` | `#[ensures(result@ == byte@)]` (zero extension) | The pinned 0.14.0 model gives identity for `u8` and numeric widening via `spec_from!` for the four wider types. This corrects the initial model assessment, as verified in Addendum 3. |
| `one()` | `#[ensures(result@ == 1)]` | Provable |
| `zero()` | `#[ensures(result@ == 0)]` | Provable |
| `count_ones`, `count_zeros` | none | Unproved: creusot-std has no `count_ones` or `count_zeros` spec and no popcount logic function. |

### 3. Empty constructors

These apply to `impl Default for BitVec<B>`'s `default`, to `new_general`, and to
`BitVec::<u32>::new`. The private fields are visible because the annotated copy is in the
same module.

```rust
#[ensures(result.nbits@ == 0)]
#[ensures(result.storage@.len() == 0)]
```

### 4. `with_capacity_general(capacity)` and `BitVec::<u32>::with_capacity(capacity)`

There is no `requires`, so the function must not panic for any `capacity`. It uses the
contract of section 1 inside `blocks_for_bits`.

```rust
#[ensures(result.nbits@ == 0)]
#[ensures(result.storage@.len() == 0)]
```

Capacity is not observed. creusot-std's `Vec::with_capacity` ensures `result@.len() == 0`
and is `check(terminates)`. Out-of-memory aborts are outside the model. The private helper
`blocks_for_bits` needs no functional `ensures`; the initial design did not use a functional contract because `bits()` is not a logic function. Addendum 3 uses the call postcondition instead. Its absence of panic follows from
section 1.

### 5. `impl IntoIterator for &'a BitVec<B>` (`into_iter`) and `BitVec::iter`

`iter` needs the same contract, because `into_iter` delegates to it.

```rust
#[ensures(result.bit_vec == self)]
#[ensures(result.range.start@ == 0 && result.range.end == self.nbits)]
```

`ensure_invariant`'s `if cfg!(test)` branch is constant `false` in the verified build.
Every `Iterator` impl in the crate must also carry an `IteratorSpec` impl: creusot-std
declares `trait Iterator: IteratorSpec` in its extern spec. That impl defines `produces`
and `completed` and proves the laws. The proof team must probe this before freezing. If
`IteratorSpec` for `Iter` cannot be given as checked definitions, the `Iter` trait
refinement stays open and must be reported as such. It must not be made `trusted`.

## Initial blockers before the addenda

Addendum 3 revisits the byte conversion, block counts, capacity and `Blocks` methods. The [inventory](api-inventory.md) records the current outcomes.

| Target | Reason |
|---|---|
| Release `set`, `push`, `from_fn_general`, `get`, `get_unchecked`, `Index` | The bit semantics go through generic `B` operators, which are opaque. `bits()` is not a logic function, so storage-index bounds (`i / B::bits() < storage.len()`) cannot be related to `nbits` generically, and neither can the panic-freedom of indexing. |
| `from_elem`, `from_bytes`, `from_fn` (u32 constructors) and their `_general` versions | Call the generic operator code (`!B::zero()`, `fix_last_block`, `<<`, `\|=`). |
| `count_ones`, `count_zeros` (primitive impls and `BitVec` methods) | No creusot-std spec for primitive `count_ones`/`count_zeros`. |
| `FromIterator<bool>`, `Extend<bool>` | The release signature lacks the `IteratorSpec` bounds Creusot needs to reason about the argument, and it calls `reserve`, which concerns capacity. |
| `iter_mut`, `IterMut`, `get_mut`, `get_unchecked_mut`, `MutBorrowedBit` (`Deref`, `DerefMut`, `Drop`) | `Rc<RefCell<&mut _>>`: no `RefCell` model. |
| `Blocks::size_hint` | **An exact contract is possible:** `#[ensures(result.0@ == self.iter@@.len() && result.1 == Some(result.0))]`, from creusot-std's exact slice `Iter::size_hint` spec. It also requires the `IteratorSpec` impl for `Blocks` (see section 5). |
| `Blocks::next`, `Blocks::next_back` | Only exact up to `B::clone`. The bodies use `.cloned()` on `&B` with a generic `B: Copy`, whose `clone` postcondition is uninterpreted. A possible contract: `None` means the remaining slice is empty; `Some(r)` means the slice loses its first (respectively last) element `x` and `B::clone.postcondition((&x,), r)`. This needs `IteratorSpec`/`DoubleEndedIteratorSpec` impls for `Blocks`. It is left unproved unless the team takes that on. |
| `Clone for Blocks` (derived) | creusot-std has no `Clone` spec for `slice::Iter`. |
| `Clone for Iter` (derived) | Not selected. It is covered by Aeneas `iter_clone_adapted_contract`. |
| Everything else | Follows the Aeneas inventory (`../aeneas/profiles/default/specification.md` §4): capacity, hashing, formatting, serde/borsh/miniserde and unsafe raw-state APIs are excluded there with reasons. |

## Historical addendum (round 2, superseded by Addendum 3 for byte conversions and Blocks)

- §2 `from_byte` for `u8`: not annotated. The macro instantiates one contract for all five
  widths, and the widths above 8 have no creusot-std `From<u8>` model, so the shared
  contract would leave four goals open. The generated `from_byte` modules close without a
  contract and are not claimed.
- §5 `IntoIterator for &BitVec`, `iter` and `Blocks::size_hint`: not annotated. creusot-std
  0.14 requires `IteratorSpec` for every `Iterator` impl, and the refinements for `Iter`
  need the semantics of the hidden generic `get`; the iterator impls are therefore hidden
  with `cfg(not(creusot))`.
- Hidden items and their reasons are listed in `api-inventory.md`. No contract in this
  specification was weakened; the claimed contracts are exactly §1, §2 (`bits`, `one`,
  `zero`), §3 and §4.

## Addendum 2 (proof role, round 4, coordinator request; reviewed independently): operator-free accessors

These release bodies use no operator on `B`. They are now exposed (the `UNHIDE` list in `scripts/annotate.py`) with these contracts:

| Method | Contract |
| --- | --- |
| `len` | `#[ensures(result == self.nbits)]` |
| `is_empty` | `#[ensures(result == (self.nbits@ == 0))]` |
| `storage` | `#[ensures(result@ == self.storage@)]` |
| `blocks` | `#[ensures(result.iter@@ == self.storage@)]`: the slice iterator ranges over the whole storage |
| `remove_all` | `#[ensures((^self).nbits@ == 0)]`, `#[ensures((^self).storage@.len() == 0)]` |

`Clone::clone` and `Clone::clone_from` for `BitVec` are blocked by the tool and stay hidden. Their bodies need `is_last_block_fixed`:

- `clone` calls `ensure_invariant`, whose `cfg!(test)` branch still has to type-check;
- `clone_from` calls it directly through `debug_assert!`.

`is_last_block_fixed` evaluates `last_block & !used_bits == B::zero()` (release `lib.rs`, in `is_last_block_fixed`). Under Creusot 0.14 a generic `==` needs `B: creusot_std::model::DeepModel`, and the compiler rejects it with E0277 (`the trait bound B: DeepModel is not satisfied`). The only way around it would be a `DeepModel` bound on the public `BitBlock` trait, or a changed release body. Neither is an annotation-only change. Without them the operator-free part of `clone` cannot be verified either. `#[trusted]` does not help, because the error is raised during type checking.

## Addendum 3 (local follow-up, before implementation)

The pinned Creusot 0.14 standard library supplies more information than the
earlier inventory used. This pass checks these additional observations while
keeping the original method bodies, trait bounds and signatures.

* Check §2's zero extension for each primitive against the installed
  `From` contracts. Count only closed implementations.
* For the default `BitBlock::bytes`, prove a positive byte count at most
  `usize::MAX / 8`. A repeated program call to `bits` need not be stable.
* For `shrink_to_fit`, prove preservation of bit length and storage contents.
  For `capacity`, prove a lower bound of eight times the stored block count,
  capped at `usize::MAX`. Neither contract observes physical allocation.
* For `Blocks`, check exact `size_hint` and one-element consumption by
  `next` and `next_back` in the appropriate direction, including the
  empty case. Relate the returned value to the source via the actual
  `Clone::clone` postcondition. Generic `Clone` does not promise identity.
  Check the iterator laws for the number of items consumed. This is a
  length model for composition, separate from the one-step contracts.

### Conditional reservation

For `reserve` and `reserve_exact`, target preservation of logical data when
`nbits + additional` fits and the allowed `B::bits` results agree across calls.
The latter condition is needed because `capacity` and `blocks_for_bits` can
otherwise observe different widths. Check width stability separately for all
five primitive implementations. This does not give a physical allocation
guarantee or a law for downstream block types.

The reservation proof can also use the exact relation to a program call via
`B::bits.postcondition`. This makes three stronger contracts expressible
without a new trait bound. Default `bytes` is exactly one eighth of an
allowed width. For a stable width, `blocks_for_bits` returns the quotient
rounded up and `storage_len_matches_nbits` tests equality with that number.

The full proof run resolved all five byte conversions. The four widening VCs
use `creusot-std-0.14.0/src/std/convert.rs` lines 277–310, where `spec_from!`
generates contracts for unsigned conversion. The generated `vc_from_byte_u16`
for example uses the model equation `result = UInt16.of_int (UInt8.t'int small)`.
No additional external specification was introduced.
