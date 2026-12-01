# CESU-8 1.1.0 verification

The `default` profile checks four private helpers from the unchanged crates.io release. The `core_adapted` profile checks the byte compatibility scans and their scalar-text contracts, encoding of valid UTF-8, and fallback decoding of arbitrary byte slices, subject to the modeled length bounds in a separately patched Rust workspace. The profiles use the same unpatched Aeneas and Charon. Public release verification coverage is 0 of 6 conversion and compatibility functions.

| Subject | Specification and evidence |
| --- | --- |
| Unchanged release | [Conversion contracts](specification.md), [default results](aeneas/profiles/default/results.md), [theorem inventory](aeneas/profiles/default/theorems.json) |
| Indexed adaptation | [Source correspondence](aeneas/profiles/core_adapted/correspondence.md), [adapted results](aeneas/profiles/core_adapted/results.md), [theorem inventory](aeneas/profiles/core_adapted/theorems.json) |

Both profiles have managed recipes for `aarch64-apple-darwin` with default Cargo features. From the repository root, prepare and run each profile.

```bash
bash cesu8/1.1.0/scripts/setup.sh
bash cesu8/1.1.0/scripts/verify.sh --offline
bash cesu8/1.1.0/scripts/setup.sh --profile core_adapted
bash cesu8/1.1.0/scripts/verify.sh --profile core_adapted --offline
```

Setup may acquire pinned sources, tools and Lake dependencies. Verification reuses those inputs and checks regeneration, clean Lake builds, theorem dependencies and input fingerprints. `--offline` requires the cache to be prepared. The version's native regression tests run separately in each profile and check the public APIs against independent oracles.

[Extraction boundary probes](verification/boundaries.md) reproduce the failures on original conversion and compatibility bodies and describe the remaining wrapper models. [The decoder finding](verification/findings/CESU8-001.md) records the separate native discrepancy between strict encoding rules and the UTF-8 fast path.

