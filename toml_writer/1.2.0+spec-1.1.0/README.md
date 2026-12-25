# toml_writer 1.2.0+spec-1.1.0

The [managed specification](aeneas/profiles/default/specification.md) and
[results](aeneas/profiles/default/results.md) describe the default feature
profile. The source comes from crates.io, pinned to the package inventory in
[source.lock.json](source.lock.json) and upstream revision
`8ffe3c590d69fab440fedb2ebb396ae1596c3e34` in crates/toml_writer.

From this version directory on the pinned macOS arm64 host run

```sh
bash scripts/setup.sh
bash scripts/verify.sh --offline
```

A prebuilt Lake dependency cache may be selected via AENEAS_LAKE_CACHE.
The version-local Cargo shim isolates extraction from inherited Cargo patches.
The [derivation](scripts/derive.py) uses a separate manifest without dev
dependencies and the [reviewed patch](verification/adaptation/extraction.patch).
The outer workspace retains the release manifest surface and its lockfile.

The [string writer supplement](aeneas/stream/README.md) checks both builder
constructors with adapted metric scans, UTF-8 slice boundaries and a model
of callback requests through the first writer error. After the managed run,
use `bash aeneas/stream/verify.sh` to replay it.

## Findings

- [TW-001](verification/findings/TW-001.md) documents invalid output from two spellings of the same key in an inline table.
- [TW-002](verification/findings/TW-002.md) records the integer type restriction on explicit formatting.
- [TW-003](verification/findings/TW-003.md) reproduces an Aeneas string literal generation error.

[Native comparisons](verification/native/README.md) reproduce both observations.
No issue or report is submitted by the verification scripts.
