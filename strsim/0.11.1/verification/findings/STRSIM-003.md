# STRSIM-003 — Generic Levenshtein assumes repeatable borrowed traversal

## Identity and classification

- Crate/version: `strsim/0.11.1`
- Component: release implementation, `strsim::generic_levenshtein`
- Kind: contract boundary
- Confidence: reproduced at pinned inputs
- Resolution: stable traversal suffices for this boundary
- First observed and last reproduced: 2026-12-01
- Upstream report and fix: not checked

## Pinned inputs

[source.lock.json](../../source.lock.json) has SHA-256
`43972d2814146dabbd4a77861f26eb5fa5eb7b26db1f313bc09aeed224940583`.
The archive has SHA-256 `7da8b5736845d9f2fcb837ea5d9e2628564b3b043a70948a3f0b778838c5fb4f`.
The profiles, Rust compiler and target are specified in the
[native evidence index](README.md). No optional features are involved.

## Expected and observed behavior

`generic_levenshtein` accepts a right operand whose shared reference
implements `IntoIterator`. That trait bound permits an implementation
using interior mutability to change its outputs between calls. The release
counts a first traversal to size its cache, then indexes that cache while
traversing again for each left element. An empty first traversal followed
by a single item in the second traversal causes an index panic at
`src/lib.rs:252`.

The documented edit distance between two sequences presumes a definite
sequence on each side. This probe establishes that a type can satisfy the
Rust trait bounds yet fail the stable-input premise needed to interpret
the API as a distance between two fixed sequences. Stable vectors in the
[native probe](README.md) serve as a control.

## Reproduction and evidence

Run `bash verification/findings/reproduce.sh` from `strsim/0.11.1`.
The [minimal reproducer](generic_iteration.rs) has SHA-256
`2e2e3566389753446b9c70065a06866f460e3b1a931e0d855d457dd10bbdde53`.
The program exits 101 in both profiles with an index out of bounds on an
empty cache. Original local logs under `.work/native-findings.My4TFs`
are listed below.

| Member | SHA-256 |
| --- | --- |
| `debug/generic_iteration.log` | `686f07ee74c1847785aac7dbb2164bc057085c77648cffec577855a7dfb8e211` |
| `release/generic_iteration.log` | `d327a3ac9678c97a9575cfd74dca822fb6c94bec338ec574dd6dd9daab3202e3` |

The Jaro family also iterates borrowed inputs multiple times, so its
mathematical contracts need stable repeated traversals as well. This
record's runtime reproduction covers `generic_levenshtein` only.
