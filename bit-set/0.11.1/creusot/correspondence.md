# Correspondence between the verified crate and the release

Release identities: bit-set 0.11.1 (`../source.lock.json`, archive SHA-256
`56d87354…691c`, restored in `../.work/source`) and bit-vec 0.10.1 (registry
archive SHA-256 `5727b15f…1269`, the version pinned by the release
`Cargo.lock`). `scripts/verify.py` re-checks both archives and the extracted
sources before every run.

## Layout

| Verified file | Release origin |
| --- | --- |
| `src/lib.rs` | bit-set `src/lib.rs` (whole file) |
| `src/set.rs`, `src/iter.rs`, `src/util.rs` | bit-set `src/set.rs`, `src/iter.rs`, `src/util.rs` (whole files) |
| `src/bit_vec/mod.rs` | bit-vec `src/lib.rs`: the `BitBlock` trait, the `bit_block_impl!` macro (u8 and u32 only), `BitVec`, `Index`, `blocks_for_bits`, `mask_for_bits`, the items of `impl BitVec<u32>` / `impl<B> BitVec<B>` that bit-set reaches, `Default`, `Clone`, `Blocks` and its iterator impls. Exact line ranges and items are listed in `scripts/vendor.json` |
| `src/bit_vec/util.rs` | bit-vec `src/util.rs` (whole file) |
| `src/bit_vec/std_models.rs` | none (trusted std models, `cfg(creusot)` only; see `assumptions.md`) |

## Mechanical check

`python3 scripts/vendor.py check` (run by `scripts/verify.py` before compiling)
removes

- annotation lines (suffix `//@`) and annotation blocks (`//@{` … `//@}`):
  contracts, loop invariants, logic functions, `IteratorSpec` impls,
  `#[bitwise_proof]`, `#[cfg(not(creusot))]` gates and ghost `snapshot!` bindings.
  `scripts/vendor.py` rejects any tagged line that is not an attribute (or its
  continuation), a `let _ = snapshot!(…);` binding or a `use`/`mod`/`extern crate`
  declaration, so no executable statement can hide behind a tag;
- glue lines (suffix `//~G`): imports of `creusot_std`, `extern crate alloc`,
  `mod` declarations for the vendored bit-vec;
- excluded-item gates (suffix `//~X`): `#[cfg(any())]` on `Debug`, `Display` and
  `Hash` for `BitSet` (excluded APIs; the vendored bit-vec has no `Debug`);

maps every adapted line (suffix `//~A<n>` or `//~M`) back to the release line
recorded in `scripts/vendor.json`, and compares the result byte-for-byte with
the listed release segments. Any other difference fails the run.

`#[cfg(not(creusot))]` annotation lines leave the native build identical; they
only keep an item out of the Creusot translation (not verified, see
`results.md`).

## Adaptations (executable or type-level changes)

| ID | Where | Release | Verified crate | Reason |
| --- | --- | --- | --- | --- |
| A0 | `bit_block_impl!` invocation | `(u8, 8), (u16, 16), (u32, 32), (u64, 64), (usize, …)` | `(u8, 8), (u32, 32)` | scope: only u32 (the default block type) is claimed; u8 is needed by `from_bytes_general` (`u8::bits()`) |
| A1 | every generic impl header; `match_words`; `mask_for_bits` | `impl<B: BitBlock> X<B>`, `fn match_words<'a, 'b, B: BitBlock>`, `fn mask_for_bits<B: BitBlock>`, call `mask_for_bits::<B>(…)` | `impl X<B>` with a module-level `type B = u32;`, non-generic `match_words` / `mask_for_bits`, call `mask_for_bits(…)` | monomorphisation B := u32. Creusot verifies generic code modularly and creusot-std gives no contract to `<B as BitAnd>::bitand` etc. for an abstract `B`, so the generic bodies cannot be proved; at B = u32 every operator is a primitive with known semantics. The function bodies are textually unchanged. `blocks_for_bits::<B>` stays generic (proved over the `BitBlock` trait contract) |
| A2 | `BitVec::grow` | `self.storage.extend(iter::repeat_n(full_value, to_add));` | `self.storage.extend(iter::repeat(full_value).take(to_add));` | `RepeatN` has no `IteratorSpec` in creusot-std 0.14 and the orphan rule forbids adding one; both push `to_add` copies of `full_value` |
| A3 | `BitSet::count`, `BlockIter::next`, `BlockIter::count` | `n.count_ones()`, `B::count_ones(k)`, `self.head.count_ones()`, `block.count_ones()` | `BitBlock::count_ones(n)`, `<B as BitBlock>::count_ones(k)`, … | after A1 the method/path syntax would resolve to the inherent `u32::count_ones -> u32` (type error); the release generic code resolves to `BitBlock::count_ones -> usize`, which is now named explicitly |
| A4 | `#[derive(Clone)]` on `BlockIter`, `TwoBitPositions`, `Iter`, `Union`, `Intersection`, `Difference`, `SymmetricDifference` | `#[derive(Clone)]` | `#[cfg_attr(not(creusot), derive(Clone))]` | Creusot 0.14 ICE ("Builtin impls of Clone should be limited to tuples and closures") on the derived clone of the `fn(B, B) -> B` field; native build identical |
| A5 | bit-vec `util::reverse_bits` | `REVERSE_TABLE[byte as usize]` | `byte.reverse_bits()` (and `#[allow(dead_code)]` on the then-unused native `REVERSE_TABLE`) | Creusot 0.14 ICE on the `static` (`expected memory, got Static`); the release table is defined by const evaluation as `tbl[i] = i.reverse_bits()` for every `i`, and the native test compares `from_bytes` of all 256 single bytes with the release |
| X | `impl Debug`, `impl Display`, `impl Hash` for `BitSet` | the three impls | gated out by `#[cfg(any())]` (`//~X`) in both the Creusot and the native build of the verification crate | excluded APIs (formatter/hasher output outside the model); the native differential test therefore does not compare them |
| M | `lib.rs` `local_prelude`, `pub use` | `bit_vec::…` | `crate::bit_vec::…` | bit-vec is a module of the verification crate instead of an external crate |

Also outside the release text: `src/lib.rs` keeps `#![no_std]`; the crate adds
`#![cfg_attr(creusot, feature(allocator_api))]` (needed only for the
`Vec<T, A>::truncate` model).

## Equivalence evidence for adaptations

Formal proofs are about the verified crate. Its correspondence to the release is
established as follows, separately from closed goals:

- A1, A3, M: type-level instantiation of the release generics at `B = u32`
  (`BitSet`'s default type parameter), with identical function bodies; the
  differential test additionally compares behaviour.
- A0, A4: no behavioural change for B = u32 (items omitted / derive gated only
  under Creusot).
- A2, A5: behaviour-changing rewrites with the same specified result; covered
  by `tests/differential.rs`.

`tests/differential.rs` (run by `scripts/verify.py` in debug and release
profiles with Rust 1.94.1) compares the verified crate against the real
`bit-set` 0.11.1 registry crate (`release` dev-dependency, which uses the real
bit-vec 0.10.1): all 256 single-byte and 1280 five-byte `from_bytes` inputs,
and 3000 pseudo-random sequences of 25 operations each over `new`,
`with_capacity`, `from_bytes`, `from_iter`, `insert`, `remove`, `contains`,
`truncate`, `make_empty`, `reset`, the four `*_with` operations, `is_subset`,
`is_superset`, `is_disjoint`, `==`, `cmp`, `partial_cmp`, the four set
iterators (`collect`, `count`, `size_hint`), `shrink_to_fit`,
`reserve_len(_exact)`, `capacity`, `extend`, `clone`, `clone_from`, `count`,
`is_empty`, `iter`, `into_bit_vec`, comparing the full representation
(`get_ref().len()`, `get_ref().storage()`) after every step. This is evidence on
the tested inputs only, not a proof of equivalence.
