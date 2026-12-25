# Recording additional CRC contracts

The [five constructor mappings](constructors.toml) use the
[managed stage2 package](../aeneas/profiles/stage2/proofs). They cover
`Crc::new` for `Table<16>` and are separate from the 85 mappings in
[report 101](https://proofs.rs/report/101). The [60 clone mappings](cloning.toml)
use a separate [Lean package](cloning). All 30 `Digest` mappings explicitly
require a `'static` reference. All 30 `Crc` mappings rely on the specified
identity model for cloning a nested array of Copy integers.

## Check the clone package

From `crc/3.4.0`, run `python3.12 publication/pack-cloning.py`. The check
reconstructs the digest of the audited Lean files and audit commands
using the [original replay receipt](../aeneas/cloning/summary.json).
It compares all methods, concrete types, static lifetime conditions
and theorem names against the [replay mappings](../aeneas/cloning/mappings.json).
The package replaces the replay's machine-local dependency path with the
default CRC profile's pinned Git dependency and lockfile.

To restore the sources from the retained replay directory, use
`python3.12 publication/pack-cloning.py --restore`. For a fresh extraction,
follow the [separate clone replay](../aeneas/cloning/README.md). Compare
the new run's `generated` and `mappings` digests against the recorded
receipt before using it as equivalent evidence. No retained local run is
needed to check the committed package or rebuild its proofs.

## Recorder

Use the [pinned recorder setup](../../../verification/aeneas-recorder.md)
and the [CRC dependency patch](README.md) in a disposable recorder checkout.
For clone discovery, apply the following additional patch after those two
patches and before rebuilding the recorder.

```sh
git apply "$CRATE_PROOFS/crc/3.4.0/publication/recorder-clone.patch"
cargo +1.94.1 test --locked --manifest-path cli/Cargo.toml concrete_api_tests
cargo +1.94.1 build --locked --manifest-path cli/Cargo.toml
```

The original matcher handles the constructor's `Table<L>` pattern.
The derived `Clone` impl instead has a type parameter `I` that must bind
to a whole type such as `Table<16>`. The patch matches whole arguments
for `Clone` and accepts an explicit static owner lifetime. Rust still checks
the function item and its trait bounds. The patch changes neither the
compiler checks nor the proof or axiom checks.

Use a clean checkout of the pushed source with the built recorder on PATH.
From `crc/3.4.0`, run each command in its own subshell.

```sh
(cd aeneas/profiles/stage2/proofs && \
  cargo +1.94.1 proofs run --manifest-path ../../../../Cargo.toml \
    --proofs-config publication/constructors.toml -- lake build)
(cd publication/cloning && \
  cargo +1.94.1 proofs run --manifest-path ../../Cargo.toml \
    --proofs-config publication/cloning.toml -- lake build)
```
