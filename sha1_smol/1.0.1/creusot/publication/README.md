# sha1_smol 1.0.1 Creusot recording package

The [local replay](../results.md) passed all selected obligations and
both native comparisons.
The [configuration](crate/proofs.toml) describes the selected adapted contracts.

The recording targets the annotated `Sha1::new`, `Sha1::reset`,
`Sha1::digest` and `Digest::bytes` methods. The build excludes
`Sha1::update`, `Sha1::from` and `FromStr for Digest`. The Aeneas
report has separate coverage and findings.

From this directory, `python3.11 check.py` checks the publication sources,
Why3find configuration, manifest and dependency pins against the proof
workspace and checks the report metadata. The publication manifest uses
the release package name and omits the local comparison dependency.
Passing this check does not prove the contracts.

Use the [recorder](../../../../verification/aeneas-recorder.md) in a clean
checkout of the pushed source. From the Creusot workspace, source
`scripts/env.sh`, put the recorder first on PATH and enter `publication/crate`.
Record the public bodies separately from the larger local replay.

```sh
cargo proofs run -- cargo creusot --no-cache --why3session -j 2 --why3find-arg=--depth --why3find-arg=5 --why3find-arg=--time --why3find-arg=5 verif/sha1_smol_rlib/impl_Sha1/new.coma verif/sha1_smol_rlib/impl_Sha1/reset.coma verif/sha1_smol_rlib/impl_Sha1/digest.coma verif/sha1_smol_rlib/impl_Digest/bytes.coma
```
