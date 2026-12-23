# Results — Creusot profile

## Status

**Passed** — `python3.11 scripts/verify.py`, run `run-hoogvf3f`, 2026-12-23, host and target
`aarch64-apple-darwin`, Creusot 0.14.0 (`toolchain.lock.json`), Rust `nightly-2026-08-03` for
the proof build and 1.94.1 for native tests. Fresh neutral workspace, `why3find --no-cache`.

| Target | Expectation | Result |
| --- | --- | --- |
| `impl_Default_for_RenameRule/default` | closed (claim) | `vc_default_RenameRule` closed — **`Default::default` terminates and returns `RenameRule::None` (release body)** |
| `impl_PartialEq_for_RenameRule/eq` | open | `vc_eq_RenameRule` not valid, as expected (uncontracted discriminant read, no postcondition) |
| `impl_PartialEq_for_RenameRule/eq__refines` | open | `refines` not valid, as expected |
| `impl_Clone_for_RenameRule/clone` | no-claim | closed, no contract |
| `impl_Debug_for_RenameRule/fmt` | no-claim | closed, no contract (formatter output not modelled) |
| `impl_Eq_for_RenameRule/assert_fields_are_eq` | no-claim | closed, derive helper |

- Native: release unit tests 2/2 and doctest 1/1 in debug and release (Rust 1.94.1); not proof.
- Fingerprints: `inputs-before.json` = `inputs-after.json` (SHA-256 `0f742f7f…e63f`); tools unchanged.
- `manifest.json` SHA-256 `46c0be8d…0c3c`. `prover_exit` is 1 because the two expected-open
  targets fail; acceptance is decided per target.

## Blockers (unchanged release bodies)

Probe run `.work/probes/probe-uep8fejb` (2026-12-23) reproduced all three blockers
([probes/README.md](probes/README.md)): `apply_to_variant` (`CharIndices` has no `IteratorSpec`),
`apply_to_field` (`Chars` has no `IteratorSpec`), `FromStr::from_str` (string-literal patterns are
unsupported constants). These methods are therefore unproved by Creusot. Their byte-level
restatements are proved with Aeneas ([adapted results](../aeneas/profiles/adapted/results.md)).

## Independent cross-check

This run adds `check(terminates)` to the previously checked return-value
contract. Creusot accepted the termination check and the unchanged constant
return body. The runner now requires exact agreement between each target's
expected roots, generated goals, proof JSON and Why3 XML.

The [isolated fixture](publication/README.md) also passed the single selected
root `vc_default_RenameRule` in both evidence formats. The [evidence summary](evidence/summary.json)
records the proof and native test hashes. The [Aeneas release proof](../aeneas/profiles/default/proofs/ReleaseProofs.lean)
already establishes the same unconditional result through
`IdentCaseProofs.default_is_none`. The Creusot draft remains a local check.
