# heck 0.5.0 — verification

This workspace investigates the latest non-yanked release selected from the
official crates.io sparse index on 2026-11-29. The unchanged distribution is
pinned by [source.lock.json](source.lock.json). The scope is all eight case
conversion families, their compatibility aliases, and the shared segmentation
and case-mapping algorithms.

See the [current results](aeneas/profiles/default/results.md) for completed
theorems, native checks, evidence identity, and remaining blockers. The
[specification](specification.md) states the functional contracts; it is not a
list of completed proofs.

The separate [Creusot workspace](creusot/README.md) investigates complete owned
conversion outputs through an explicit scalar-pipeline adaptation. Its
[results](creusot/results.md) distinguish checked contracts from the original
release and formatter behavior. The two verifier environments are independent.

The default profile keeps Aeneas and Charon unmodified. The release's shared
algorithm encounters unsupported string-iterator and formatting boundaries.
An explicit Rust source adaptation factors segmentation into a classified-input
scanner actually called by the derived implementation. Its proof scope and the
separate release-correspondence obligations are described in
[correspondence.md](verification/correspondence.md).

The native findings are [HECK-001](verification/findings/HECK-001.md), a mismatch
between the prose word-boundary rules and release behavior, and
[HECK-002](verification/findings/HECK-002.md), the difference between positional
sigma handling and Unicode default contextual lowercasing. These records do not
assert a memory-safety defect or an unambiguous implementation-contract violation.

Run the managed workspace from the repository root:

```sh
bash heck/0.5.0/scripts/setup.sh
bash heck/0.5.0/scripts/verify.sh
```

Use the profile's results to determine which target, feature set, tool revisions
and proof inputs have actually passed. See the [Creusot adaptation](https://proofs.rs/report/44)
and [Aeneas report](https://proofs.rs/report/48) for their respective scopes.
