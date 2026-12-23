# STRSIM-002 — The README's Jaro–Winkler example fails

## Identity and classification

- Crate/version: `strsim/0.11.1`
- Component: release README, usage example on lines 64–65
- Kind: documentation mismatch
- Confidence: reproduced at pinned inputs
- Resolution: open in the tested release
- First observed and last reproduced: 2026-12-01
- Upstream report: unknown for this discrepancy. [Issue #24](https://github.com/rapidfuzz/strsim-rs/issues/24) concerns historical tolerances for the same example.
- Upstream fix: not checked

## Pinned inputs

[source.lock.json](../../source.lock.json) has SHA-256
`43972d2814146dabbd4a77861f26eb5fa5eb7b26db1f313bc09aeed224940583`.
The archive has SHA-256 `7da8b5736845d9f2fcb837ea5d9e2628564b3b043a70948a3f0b778838c5fb4f`.
The profiles, Rust compiler and target are specified in the
[native evidence index](README.md). No optional features are involved.

## Expected and observed behavior

The README expects `jaro_winkler("cheeseburger", "cheese fries")` to be
within `0.001` of `0.911`. The result is `0.8666666666666666`, which
agrees with the API rustdoc example at `src/lib.rs:218`. The release
changelog records the four-character cap introduced in 0.11.0. This example
has a six-character common prefix, so its boost is now based on four.
The documentation example can use the same expected score as rustdoc.

## Reproduction and evidence

Run `bash verification/findings/reproduce.sh` from `strsim/0.11.1`.
The [minimal reproducer](jaro_winkler_readme.rs) has SHA-256
`aacc0b0b12f59564d3e00717acc607d7d558edf18a7031ea82433fa05b0b032f`.
The comparison exits 101 in both profiles. Original local logs under
`.work/native-findings.My4TFs` are listed below.

| Member | SHA-256 |
| --- | --- |
| `debug/jaro_winkler_readme.log` | `fe3043f37e84cedf4eeeb521971cd978f03d66685c00c5563b081a181eb8183d` |
| `release/jaro_winkler_readme.log` | `6673c4639edde1c30c2a7ca535b2c4b7d3991505922f8d13a0adbe62e838afd9` |
