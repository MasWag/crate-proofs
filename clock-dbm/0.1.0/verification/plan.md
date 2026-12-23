# Release verification scope

Target: clock-dbm 0.1.0, the only version in the public sparse registry index
queried on 2026-11-13; not yanked. Archive SHA-256:
`495398a8c1006f5c27c917ead62121ddd44392594ddbbb960e50b3af8d15664a`.
The registry API returned HTTP 403, so the public sparse index supplied the
version and checksum. Both index and archive are retained in `../upstream/`.
The fetched endpoints were `https://index.crates.io/cl/oc/clock-dbm` and
`https://static.crates.io/crates/clock-dbm/clock-dbm-0.1.0.crate`.
The archive's VCS metadata identifies `c49ca19e29d302ae4c97a6517e99a6517b19999c`;
Git-to-archive equivalence is not asserted. Verification targets archive bytes.

The upstream specification is the Rust contracts in `src/`, with the algorithm
guide and `verification/PROOF_STATUS.md` included in the archived release.
No new contracts or Rust source adaptations are planned. Existing historical
logs in that archive are not evidence of our fresh run.

## Coverage ledger

| Core | Intended guarantee under the existing contracts |
| --- | --- |
| Packed bounds | strict/weak/infinite ordering, exact checked addition, range validation |
| Full Floyd–Warshall closure | successful zone preservation, canonicality, emptiness and range-error provenance |
| Single and batch constraints | exact successful conjunction, incremental closure and skip paths |
| Future, past, reset, free | exact valuation transformations and canonicality |
| Intersection and inclusion | exact successful intersection and semantic queries |
| ExtraM | entrywise normalization, canonical result and overapproximation |
| SharedDbm | wrapper refinement and snapshot isolation relative to the trusted Rc model |
| Workspace, constructors and helpers | invariant preservation and supporting lemmas |

Select every generated obligation, including trait refinements and ghost lemmas.
Default features (no optional features), native macOS arm64. Ordinary native
tests and the release's 21 negative controls are separate checks.
Excluded: hashing and formatting, allocation failure, a universal termination
claim, ExtraM idempotence and finite-image counting, automaton-level reachability,
and a separate theorem for macro expansion. Preserve the release's arithmetic
range premises; do not promise every operation returns Ok.

Trusted boundary: Rust and Creusot translation, Why3 and SMT solvers,
creusot-std 0.14.0 models, and the release's three Rc extern specifications
(get_mut, strong_count, unwrap_or_clone). No application algorithm assumptions
are added. The Rc implementation itself is not proved.

## Execution and evidence

Use the already installed upstream-pinned Creusot 0.14.0 environment at
`~/.local/share/creusot-v0.14.0`, nightly-2026-08-03, with its own prelude and
prover configuration. The root repository's `.cargo/config.toml` patches
creusot-std; a fresh `/private/tmp` workspace avoids this without modifying it.
Use the distributed Cargo manifest and lockfile unchanged. Record locked Cargo
metadata to identify actual dependency sources. Fingerprint copied inputs,
selected dependencies, compiler libraries, installed provers and models before
and after execution. Run the upstream full gate with fresh outputs/cache.
Reconstruct root obligations through Why3 and compare all generated sessions;
require a positive total and no missing/open goals.

See [the publication summary](publication-summary.md) for the historical results.
