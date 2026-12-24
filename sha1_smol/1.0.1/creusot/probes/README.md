# Release probes and blocker analysis

## Release probes (primary, 2026-12-15)

The unchanged release `src/lib.rs` and `src/simd.rs`, with only `extern crate creusot_std;` added, were compiled with `cargo creusot` (Creusot 0.14.0, `nightly-2026-08-03`) in an isolated workspace. Logs were kept in the session scratch workspace (`sha1-creusot-probe/probe{1,2,3}.log`), not in the repository.

1. Derived `PartialEq`/`PartialOrd`/`Ord` (on `Sha1`, `Sha1State`, `Digest`, `DigestParseError`, `u32x4`) fail with 16 `E0277` errors: Creusot's comparison models need a `DeepModel`. Comparisons are out of the Creusot scope and are covered on the Aeneas side, so the proof build `cfg`s these derives out.
2. With the derives excluded, `as_block` (lib.rs 92–98) is rejected: "Dereference of a raw pointer is forbidden in creusot". Specification adaptation A1.
3. With A1 applied, `for chunk in input.chunks(64)` fails because `core::slice::Chunks<u8>` has no `IteratorSpec` (an orphan-rule boundary: the trait and the type are both foreign, so the workspace cannot add the impl). Warnings report no contracts for `chunks`, `clone_from_slice` (4 calls) and array range `index`/`index_mut` (4 each). Adaptations A2, A3 and models M-ARRAY-INDEX/M-ARRAY-INDEX-MUT.

## Blocker: composing C-INPUT with the `update` closure (C-UPDATE, C-FROM-*)

C-INPUT is stated, as the specification requires, by chaining the closure's `postcondition_mut`, and it is proved generically for every `F: FnMut(&[u8; 64])`. Using it in `Sha1::update` requires, at the call site:

* the C-INPUT precondition: every closure state `g` with `Chain(clo, bs[..j], g)` accepts block `j`, i.e. `(*g.len)@ + 64 ≤ 2^64 − 1`; and
* from the postcondition `∃ g. Chain(clo, bs, g) ∧ resolve(g)`, the captured values `*g.len = len + 64·n` and `(*g.state).state@ = hashBlocks_code(state, bs)`.

Both facts hold, but each needs induction over the length of `Chain` with a motive that mentions the closure's captured variables (`*c.len`, `*c.state`) at intermediate states. In Creusot 0.14.0 a closure's captures cannot be named in Pearlite outside the closure's own contract (the closure type is anonymous and its upvars have no field syntax; `creusot/src/backend/closures.rs` only exposes them through the generated `precondition`, `postcondition_mut`, `hist_inv` and `resolve`). Every predicate expressible over the closure type from outside (`precondition`, `postcondition_mut`, `postcondition_once`, `hist_inv`, `resolve`, equality) relates states to other states or to the fixed final prophecies, so no admissible motive exists. A generic induction lemma with the closure's precondition as motive is not sound either: the precondition depends only on the captures and the block, not on the block's position, so it is not preserved for unreachable states when the message repeats a block.

Ways to close it, none of which this run may take without a specification decision: (a) a proof-only ghost history argument to the closure (changes `F`'s signature, excluded by the specification); (b) naming the closure type (a named struct implementing `FnMut`, an executable change outside A1–A4); (c) a future Creusot feature exposing closure captures in Pearlite. `update` and `from` are therefore excluded from the proof build and recorded as blocked; the closure contract C-UPDATE-CLOSURE was not separately established.
