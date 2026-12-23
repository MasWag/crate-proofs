# Creusot release probes

The original release was tested on aarch64-apple-darwin with the installed Creusot 0.14.0 and nightly-2026-08-03. Both commands below run from the version's Creusot directory. Each creates a temporary Cargo workspace outside the repository, avoiding the ancestor Cargo patch. The release has no optional features or production dependencies. The probes use the proof workspace's lockfile and Creusot dependency.

```sh
bash scripts/release-probe.sh
bash scripts/probe-methods.sh
```

The first probe copies both original Rust files and only appends an extern crate declaration to load the contracts. It compares the staged files against the restored release before translation and checks that Cargo resolves the registry model. On 2026-12-14 translation exited 1 with nine E0277 errors. Split and ShortFlags need IteratorSpec. Derived equality and comparison require DeepModel on RawArgs, ArgCursor and ParsedArg. No body proof was obtained from this probe.

The second probe takes original source ranges to separate those requirements from other issues. It collects diagnostics across three independent selections. The command finishes even if translation of an individual selection fails.

| Selection | Outcome with the stock library models |
|---|---|
| Raw argument access, remaining and insertion | The generic insertion iterator needs IteratorSpec. The borrowed conversion OsString::as_os_str lacks a contract. |
| Parsed argument predicates, value and display | OsStr::is_empty has no contract. Equality with str encounters missing or incompatible deep models. Translation stops before resolving all the later operations. |
| Private is_number | Translation emits a warning that str::as_bytes would impose an impossible precondition. Producing Coma alone gives no correctness result. |

These are failures of this configuration and selection. The independent [native counterexamples](../../verification/findings/README.md) can be reproduced without Creusot. A valid index is needed before the two unchecked range operations. An accepted numeric grammar including the empty payload describes what the release does even though the bare-dash interpretation remains questionable.

## Cursor mutation check

The isolated cursor trial closed the next_os body and its closure obligations. I changed only the amount in `cursor.cursor.saturating_add(1)` to 2 in a fresh copy of that trial. The specification still requires a saturated increment of 1. Why3find exited 1 and the only open root for this method was `vc_next_os`. A concrete mismatch is an initial zero cursor on an empty list, where the mutation produces 2 instead of 1. This is a sensitivity check on the cursor contract. It is separate from the positive proof and was not an observed defect in the release.

The [mutation script](../scripts/negative-control.sh) performs the same edit in a temporary copy of the maintained tree. The first isolated diagnostic is stored locally under `.work/negative-trial.log`.
