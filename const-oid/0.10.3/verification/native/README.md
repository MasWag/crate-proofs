# Native comparisons

From this version directory, run:

```sh
scripts/native-comparisons.sh /private/tmp/const-oid-0.10.3.crate
```

The argument can point to any local copy of the release archive at the checksum
in [source.lock.json](../../source.lock.json). The script compiles unchanged
release sources with Rust 1.94.1 and default features (no optional features).
It uses explicit unoptimized/checked and optimized/unchecked builds and leaves
each new run's logs under ignored `.work`.

The run on 2026-12-13, `.work/native-comparisons.zhAu9J`, passed 8 tests per
profile on `aarch64-apple-darwin`. Each profile compared 32,520 supported-root
OIDs against an independent integer base-128 encoder and covered public
conversion, iterator, display, append, parent and prefix behavior. The tests
labeled `reproduces_*` pass when the release exhibits the recorded discrepancy.
The parser abort test runs its child in a separate process.

| Local-only run member | SHA-256 |
| --- | --- |
| `rustc.txt` | `a323109dfabfd30645bdf92aa834b93f71294c582ab67b977485d7f355ceba9a` |
| `debug/comparisons.log` | `ba3cfa571fb9b37cee994d3ab3bd4e871286de11bc47c90b3b6b8aba600148c5` |
| `release/comparisons.log` | `c60f8c6be612cc01c4716e7d05b7d455c1df4cc3db1b82b02fe7baf5fada158b` |

[comparisons.rs](comparisons.rs) SHA-256 at the time of the run was
`14672948b1eb8a7035a2681a38541dc4a0ef64ea5e63cc53ecf0afc878874b80`.
The release archive checksum was
`be95d4a884358a21a199689323c29e9256b4a1b315e22f183d155422041d3a9a`.
The release VCS revision was `3c35e972cd4bbaf72c947364fdb964f8f95c3e9a`.
The source lock SHA-256 captured during the investigation was
`d5b89d722795945a02f6a6cd92eea14d0769641f3025151b7773c4c3159c5d2a`.

These checks establish observations of the native release.

An independent rerun on 2026-12-13 under the same conditions reproduced all five findings. Both profiles passed all eight checks. The retained logs are local to `.work/native-comparisons.VkXap0`.

- `debug/comparisons.log` SHA-256 `1512917d731921d52365cc3c50253c8065e09f9424ca394f025b957ac26c4bc0`
- `release/comparisons.log` SHA-256 `b06516ed2d7ba108bcf71682e09e737b02f5f0cb2711ac753c833a1cbfd940ee`
