# Trusted models and verifier base

The proof trusts Creusot 0.14.0, Why3, the provers and creusot-std 0.14.0 as pinned in [toolchain.lock.json](toolchain.lock.json) and the Cargo lock. It adds three `extern_spec!` models of `core` items in [src/models.rs](src/models.rs). These are the only trusted items in this workspace. No application function, closure or lemma is trusted.

## Added standard-library models

| ID | Item | Assumed semantics | Not guaranteed |
| --- | --- | --- | --- |
| M-ROTL | `u32::rotate_left(self, n)` | Total (no precondition). For `0 < n < 32` the result is `rotl(self, n) = (self << n) \| (self >> (32 − n))`, which is `((x·2^n) mod 2^32) + ⌊x / 2^(32−n)⌋`. The release only uses `n ∈ {1, 5, 30}`. | Any value for `n = 0` or `n ≥ 32`. |
| M-ARRAY-INDEX | `<[T; N] as Index<I>>::index` for `I: SliceIndexSpec<[T]>` (here `Range<usize>`, `RangeTo<usize>` on `[u8; 64]`, `[u8; 128]`, `[u8; 8]`) | Forwards to creusot-std's slice model: requires `ix.in_bounds(self@)`, result has `ix.has_value(self@, *result)` (the subsequence). This is core's `impl Index<I> for [T; N] where [T]: Index<I>`, which coerces to the slice. | Index types outside `SliceIndexSpec`; the panic message. |
| M-ARRAY-INDEX-MUT | `<[T; N] as IndexMut<I>>::index_mut` | As above, and the final array has `ix.has_value((^self)@, ^result)` and is unchanged outside the range (`resolve_elswhere`). | As above. |

The out-of-bounds case is a precondition, so every call site carries a proof that the range is in bounds; no panic path is assumed away.

## creusot-std models used unchanged

These are creusot-std 0.14.0's own specifications and are part of the verifier's trusted base, not added assumptions: `u32`/`u64`/`u8` arithmetic as bit-vectors (`wrapping_add` is bit-vector `+`, checked `+`, `*` and `+=` require no overflow), `^`, `&`, `|`, shifts with the amount below the width, integer `as` casts (truncation or zero extension); `<[T]>::len`, `is_empty`, `split_at`, `copy_from_slice`, slice `Index`/`IndexMut` with ranges; `<&[T; N]>::try_from(&[T])`; `Result::unwrap`; `core::cmp::min`; `<[T]>::iter_mut`, `Iterator::enumerate` and their `IteratorSpec`; and the closure model (`FnMut`, `precondition`, `postcondition_mut`, `hist_inv`, `resolve`).

## Scope limits

The models are stated for the selected target, `aarch64-apple-darwin` (`usize` is 64 bits). The proof covers the annotated copy in `src/`; its relation to the release is the subject of [correspondence.md](correspondence.md). Non-termination is not excluded by these contracts beyond what Creusot checks for loops with invariants.
