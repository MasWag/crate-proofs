# Creusot results for sha1_smol 1.0.1

## Verified local selection, 2026-12-24

Run `run-dn1mh47f` on macOS arm64 proved **121 of 121 roots in all 55
selected modules** with Creusot 0.14.0. Both Why3 session XML and proof
trees matched the full inventory, and the before/after fingerprints matched.
See the [summary](evidence/verified-summary.json) and the [adaptations](correspondence.md).
The full sessions are in `.work/runs/run-dn1mh47f`. This is a local result.

The runner solves the three large bodies separately. The input and process
groups use a 2-second solver setting and depth 4, digest uses 5 seconds
and depth 5, and the other 52 modules use 1 second and depth 2 with hammer
level 1. Caching is off throughout. Naming the equality in two helper
contracts avoids expansion of repeated subterms in the process goal.
The definition is ordinary equality. No Rust operation changed in this run.

## Earlier attempts

The local records under `.work/runs/` describe Creusot 0.14.0 on
`aarch64-apple-darwin` without optional crate features.

| Run | Evidence | Interpretation |
| --- | --- | --- |
| `run-di_lkhn6` | Inventory only, 54 modules and 120 roots | Earlier inventory |
| `run-fngew96b` | Inventory only, 55 modules and 121 roots | Its `draft.json` matches [targets.json](targets.json) |
| `run-n3bmhqc5` | `compile_exit = 0`, status `incomplete` | The uncached prover invocation timed out after 5,400 seconds |
| `run-fp4x372s` | Successful compile log and initial fingerprints | No retained `result.json`, proof sessions or final fingerprints |

The earlier timeout records no verdict on individual obligations. The subsequent successful run is recorded above.

## Contract scope

The following rows describe [specified contracts](specification.md). The results are partial correctness contracts for the selected verification copy.

| Contracts | Scope and status |
| --- | --- |
| CR-HELPERS, CR-PROCESS | Checked SIMD-emulating helpers and `Sha1State::process` against the `compress_code` transcription. Proved. |
| CR-AS-BLOCK, C-INPUT | Block conversion and buffering with a generic callback under its required preconditions. The verification copy uses adaptations A1–A3. Proved. |
| C-NEW, C-RESET | Initial and reset states representing the empty message. Proved. |
| C-DIGEST, CR-BYTES | Finalization of a represented message whose bit length fits in `u64`, and big-endian serialization. Proved. |
| C-UPDATE-CLOSURE, C-UPDATE, C-UPDATE-SEQ | Blocked by the captured-state reasoning described below. |
| C-FROM-SLICE, C-FROM-STR | Blocked by C-UPDATE. |
| C-PARSE-RELEASE, C-PARSE-RELEASE-GENERAL | Outside the attempted Creusot selection. The intended parser contracts are separately refuted by the release examples SHA1-002 and SHA1-003. |

The inventory also includes derived implementations, operators and specification
lemmas. Counting those modules as API proofs would overstate coverage.

Formulation notes, all recorded in [correspondence.md](correspondence.md#specification-correspondence-notes): C-INPUT's `Chain(f, bs, ^f)` is stated as `exists g. Chain(f, bs, g) && resolve(g)` because `f` is consumed by value; `Chain` quantifies the block reference existentially, which is equivalent because a `&[u8; 64]` is modeled by its bytes; C-DIGEST's `pad(m)` takes the `u64` bit length `bits` with `bits@ = 8·|m|`, unique under `inDomain(m)`; `rep` and `bytes` use `ext_eq`, which is equivalent to `==`.

## Blocked contracts

C-UPDATE needs, at `update`'s call of `Blocks::input`, both the C-INPUT precondition for every reachable closure state and the closure's captured `len`/`state` after the whole chain. Each requires induction over the chain with a motive naming the closure's captured variables, which Creusot 0.14.0 cannot express outside the closure's own contract; a generic induction with the closure precondition as motive is unsound for repeated blocks. The specification forbids the workarounds (a ghost history argument or a named closure type). `update` and `from` are therefore `cfg`-excluded from the proof build, and C-UPDATE-CLOSURE was not separately established. Details: [probes/README.md](probes/README.md#blocker-composing-c-input-with-the-update-closure-c-update-c-from-). The blocker concerns how to express this proof. Separate Aeneas results on rewritten copies cannot close these Creusot goals.

## Trusted models

Three `extern_spec!` standard-library models in [src/models.rs](src/models.rs): M-ROTL (`u32::rotate_left`), M-ARRAY-INDEX and M-ARRAY-INDEX-MUT (array range indexing forwarding to the slice model). See [assumptions.md](assumptions.md). No application code is trusted.

## Native comparison

The [native harness](native/comparison.rs) passed 64,819 comparisons in
debug mode and another 64,819 in optimized mode against the checksum-pinned
original release. These observations do not prove equivalence of adaptations
A1–A3 for every input.

## Cross-tool boundary

The Creusot specification uses `compress_code`, a transcription of the
release compression code. The Aeneas adapted profile has its own Lean
statements about compression. There is no checked bridge to the Creusot
transcription, and this workspace establishes no end-to-end digest result.
