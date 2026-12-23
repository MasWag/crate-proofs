# unicode-ident 1.0.27 — Aeneas verification

This workspace investigates the latest non-yanked release selected from the
official crates.io index on 2026-11-30. The [source lock](source.lock.json)
identifies the unchanged archive and complete restored inventory. The release
classifies characters using the Unicode 18.0.0 `XID_Start` and `XID_Continue`
properties.

See the [current results](aeneas/profiles/default/results.md) for proved
contracts, target scope, fresh evidence and remaining blockers. The
[specification](aeneas/profiles/default/specification.md) states intended public
contracts; its presence does not mean the public Rust bodies have been proved.
The independent reference comes from the official Unicode data, rather than
from the crate's compressed tables.

The default profile uses unmodified pinned Aeneas and Charon. Extraction probes
and explicit source adaptations are recorded separately from generated-body
proofs. Numeric table lookup, correspondence with the Unicode ranges and
correspondence with the release's character wrappers must not be conflated.
Native comparisons and target-specific findings are separate evidence.

The [native census](verification/native-results.md) compares both release APIs
against the complete official scalar properties on a 64-bit host. The
[16-bit target finding](verification/findings/UNICODE-IDENT-001.md) records
incorrect supplementary-character classification in MSP430 code generation,
with an explicit distinction between compilation and device execution.

Run the managed workflow from the repository root:

```sh
bash unicode-ident/1.0.27/scripts/setup.sh
bash unicode-ident/1.0.27/scripts/verify.sh
```

Consult the results for the exact toolchain, platform and prerequisites that
were used. The separate [Creusot report](https://proofs.rs/report/45) covers adapted classifiers on a 64-bit target.
