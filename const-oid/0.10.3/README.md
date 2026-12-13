# const-oid 0.10.3 verification

The managed Aeneas and Lean profile verifies selected OID append, decoding and
buffer operations in the default feature set on Apple arm64. Start with the
[specification and coverage](aeneas/profiles/default/specification.md) and the
[results](aeneas/profiles/default/results.md).

From the repository root, provision the pinned release and tools, then verify.

```sh
bash const-oid/0.10.3/scripts/setup.sh
bash const-oid/0.10.3/scripts/verify.sh --offline
```

Setup can use a previously prepared shared tool store and an explicitly selected
Lean package cache in `AENEAS_LAKE_CACHE`. Both setup and verification support
`--offline` when the exact required source, tools and package revisions are
already available. The version-local wrappers isolate extraction Cargo calls
from the repository's inherited Cargo patch. The package at the version root
retains the release's features, dependencies, test targets and lockfile.

The [extraction diff](verification/adaptation/extraction.patch) applies only to
the separate default-feature extraction workspace. The [native comparisons](verification/native/README.md)
exercise the unchanged release, and the managed run repeats them on both the
unchanged and derived sources. [Release findings](verification/findings/) record
the observed discrepancies and their individual evidence.
