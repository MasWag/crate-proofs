# Recording the 85 stage 2 contracts

This is the selection used for [report 101](https://proofs.rs/report/101).
The December 25 managed profile has 90 mappings, including five additional
sixteen-lane constructors. The recording selection below retains the earlier
85 and excludes the separate cloning experiment.

The [publication configuration](stage2.toml) uses the audited profile's
85 mappings. The [managed verification results](../aeneas/profiles/stage2/results.md)
also cover extraction, the larger theorem inventory and native checks.

Follow the [recorder setup](../../../verification/aeneas-recorder.md).
When using the optional dependency cache, apply this extra patch in the
disposable proofs-rs checkout after the shared patch and before building.

```sh
git apply "$CRATE_PROOFS/crc/3.4.0/publication/recorder-cache.patch"
```

The extra patch leaves the local Lake dependency `«crc-proofs»` to build
from `../../default/proofs` in the same checkout. It checks that the
resolved path stays in the crate. The external Git dependencies retain
the recorder's URL, revision and tracked source checks. The Aeneas remote
URL in this profile's manifest includes the `.git` suffix.

From a clean checkout of the pushed source, with the recorder first on PATH,
run the following in the repository root.

```sh
cd crc/3.4.0/aeneas/profiles/stage2/proofs
cargo +1.94.1 proofs run --manifest-path ../../../../Cargo.toml \
  --proofs-config publication/stage2.toml -- lake build
```
