# Release transitions and UTF-8 helper

This supplemental Aeneas run checks unchanged `anstyle-parse` 1.0.1 bodies with
default features on `aarch64-apple-darwin`. From the crate root, after the
[managed setup and adapted run](../../README.md#commands), run

```sh
bash aeneas/release/verify.sh
```

Each run uses a fresh ignored directory under `.work/runs/release-*`. The
script verifies release file hashes, selected tool binaries and the nightly
`core/src/result.rs`, runs Charon offline and compiles the generated Aeneas
split files with Lean 4.35.0. It checks proof dependencies in `audit.log` and
compares input fingerprints before and after. No managed receipt or report
is produced.

## What the proofs establish

[`spec.py`](spec.py) directly imports text from the independently written
[specification](../profiles/adapted/proofs/Specs.lean). It retains the state
machine, representation predicates, callback trace, step semantics and five
public contract clauses. Only the five adapted Rust entry point names in those
clauses are replaced with their generated release counterparts.

* [`ReleaseTable.lean`](ReleaseTable.lean) proves the two indices in
  `state_change_` are in bounds, decodes both nibbles of every packed byte and
  checks the priority of the Anywhere row. `ReleaseProofs.stateChange` then
  proves the result is exactly `specTransition` for all 16 states and 256
  bytes, using Lean kernel evaluation.
* [`Small.lean`](Small.lean) checks `TryFrom<u8>` for both enums, including
  `Err(raw)` above 15. The extracted library method `Result::copied` is used
  directly. Under `ParamsRepr`, both `Params::iter` and `IntoIterator for
  &Params` return an iterator over the input positioned at group zero.
* [`ReleaseUtf8.lean`](ReleaseUtf8.lean) proves `utf8_step` for
  `Parser::process_utf8` under `Abs` and a current state of `Utf8`. It checks
  the accumulator call, optional print and post-state against `StepRealizes`
  for the frozen `specPure`. The accumulator and performer are generic.
  This theorem makes no termination guarantee for external callbacks.

## Model boundaries

[`FunsExternal.lean`](FunsExternal.lean) supplies an interpretation for
the two `transmute` calls. Both destination types are fieldless
`#[repr(u8)]` enums. A byte is interpreted as the constructor whose generated
discriminant equals that byte. A missing match fails the model. The proofs
`state_cast`, `action_cast`, `unpack_eq` and `nibble_tags` show that every
actual argument is a valid discriminant, both casts succeed and the two
returned discriminants are exactly the low and high nibbles. Correspondence
of this interpretation to Rust's representation rules is a modeling
assumption. No general theorem about unsafe Rust or invalid casts is claimed.

The generated Lean uses local arguments named `state` and `params` that
shadow namespaces. The imported syntax rules qualify seven exact global names
with `_root_.anstyle_parse`. The generated files are left untouched. Charon's
broad `IntoIterator` selector also visits unrelated library items. Aeneas
warns about missing iterator and range methods. The external templates are
never imported. `TypesExternal.lean` only imports Aeneas and no extra
iterator model is needed by the generated definitions.

The full release `Parser::advance` still reaches the unsafe slice conversion
and raw-pointer dereference in `osc_dispatch`. Making only that helper opaque
in a diagnostic extraction also leaves a translation error at `byte as char`
in the Print arm of `perform_action`. The replay excludes partial translations
and application stubs. Whole-step and sequence results in the adapted profile
continue to apply only to those verification copies under their stated
premises.

## Local replay evidence

On 2026-12-25 run `release-Xn0VoPE0` passed. The eight generated function
roots and 23 public theorem roots depended only on subsets of `propext`,
`Classical.choice` and `Quot.sound`. The before and after input fingerprints
matched. The generated types, functions, projected contracts and axiom log
were byte-identical to the preceding run `release-lykD7oGN`.

| Artifact | SHA-256 |
| --- | --- |
| `before.sha256` | `90c82280b3583dc836c57ec83f46376dc0480b5f89bd4afa39c64943f83557ca` |
| `audit.log` | `6fabc1c3f4e8f15431cbb372e1ef882f172f2b0e49ae4a41fb11995c2f5106d0` |
