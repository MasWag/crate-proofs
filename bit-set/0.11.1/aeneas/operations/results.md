# Evidence for C11–C14

Run `operations-DE3AbigC` passed on 2026-12-26 on `aarch64-apple-darwin`.
The release extraction uses `--no-default-features`, the default profile
[toolchain](../profiles/default/toolchain.lock.json) and Lean 4.35.0.
The generated files matched [their hashes](generated.sha256). The source
checks and before/after comparisons passed. All modules compiled with
warnings treated as errors. The [audit](Audit.lean) checked the four public
proofs, four generated functions, four auxiliary results and the existing
operator-law witness. Each depends only on `propext`, `Classical.choice`
and `Quot.sound`.

## Assumptions

* T1 requires a valid storage length and clear unused bits in both inputs.
  The [model](../profiles/default/proofs/Model.lean) specifies the operator
  laws. The proof reuses arithmetic and set reasoning from the adapted
  profile, with the statements and proof steps checked against this
  fresh extraction. No adapted Rust or generated adapted code is imported.
* T2 and T3 abstract allocation capacity and assume successful allocation.
  The proof makes no general memory-safety claim for unsafe code.
* T4 trusts the translation and the Aeneas models of integer arithmetic,
  shifts and bit operations, comparisons, checked addition, minimum,
  option handling, ranges, slice and vector access and update, mutable
  borrow returns, slice iteration, enumeration, take and into-iteration.
  The local [types](TypesExternal.lean) and [definitions](FunsExternal.lean)
  implement chain, repeat, skip via successive iterator steps, option
  cloning and the slice iterator length hint. The finite trace proof
  checks the composition of these models through the end of iteration.
  Agreement with optimized Rust library iteration remains trusted.
* The only `Vec::extend` input in the selection is `repeat_n` of a copied
  block. The model represents it as a replicated list and extends the
  vector by list append with a length check. The theorem uses this only
  for zero `u32` blocks with identity cloning. It makes no claim about
  arbitrary iterator specialization, drop effects or allocation strategy.

## Unverified iterator path

C20, `is_disjoint`, uses the lazy `intersection` iterator. A separate
probe reached Aeneas errors for the function-pointer field of
`TwoBitPositions` in `src/iter.rs` lines 183–187, the cast of `bitand`
at line 86 and the indirect call at line 254. The successful extraction
excludes that path. The in-place intersection proof does not establish
correctness of the lazy iterator or of `is_disjoint`.

## Native tests

On the same host, each command passed 24 tests. These executions are
separate from the formal contracts.

```sh
cargo +1.94.1 test --locked --offline --test set
cargo +1.94.1 test --locked --offline --no-default-features --test set
cargo +1.94.1 test --locked --offline --all-features --test set
```
