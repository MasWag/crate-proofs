# Verification results for heck 0.5.0

The managed default profile passed on 2026-11-30 Japan time
(`default-h5gq4_j6`, `aarch64-apple-darwin`, release feature set).
It regenerated both maintained Lean files byte for byte, rebuilt the local
Lean package, and audited seven named theorems. The before and after input
fingerprints match. The audit allows only `propext`, `Classical.choice`, and
`Quot.sound`; the three forwarding theorems use no axioms.

## Checked contracts

| Subject | Checked guarantee |
| --- | --- |
| Release `<T as ToSnekCase>::to_snek_case` | Exactly the modeled result of the supplied `ToSnakeCase::to_snake_case` call. |
| Release `<T as ToShoutySnekCase>::TO_SHOUTY_SNEK_CASE` | Exactly the modeled result of the supplied `ToShoutySnakeCase::to_shouty_snake_case` call. |
| Release `<T as ToPascalCase>::to_pascal_case` | Exactly the modeled result of the supplied `ToUpperCamelCase::to_upper_camel_case` call. |
| Adapted `next_boundary` | Returns successfully for every classification slice and a start at or before its length. Its result equals the first-boundary function on the specified suffix. At an actual word start before the end, the result is strictly later and is the first positional cut or the run end. |
| Adapted `scan_boundaries` | Returns successfully in the Aeneas model for any classification slice. Its spans form the unique partition from zero to the slice length. Spans are adjacent, nonempty, ordered and bounded, and their interior endpoints are exactly the specified positional cuts. An empty slice yields no spans. |
| Independent positional specification | Resetting history at a valid word start finds the first positional cut, and at most one complete partition satisfies the specification. |

The release forwarding proofs quantify over the modeled trait dictionaries and
establish equality of the entire result, including modeled failure and
divergence. Whether a supplied operation succeeds and produces the expected
case conversion remains open. All eight primary owned conversions and all
eight `Display` implementations remain outside the checked public scope.
The scanner runs in the adapted implementation on a single preclassified
alphanumeric run. Its spans count scalar classifications. The proofs do not
cover Unicode classification or mapping, run splitting, the relation to UTF-8
byte offsets, callbacks, formatting, or physical allocation. The checked
vector model uses a representable length bound. See the
[functional specification](../../../specification.md) and
[release correspondence](../../../verification/correspondence.md).

## Extraction of unchanged release cores

The release probes used the pinned Charon and Aeneas with the distributed
extraction Rust sysroot. Charon emitted LLBC for every probe.

| Root | First relevant Aeneas or output boundary |
| --- | --- |
| `transform` | Aeneas rejects an outer-loop continue in the nested scan, then encounters an unsupported `core::str::pattern` signature. |
| `lowercase` | Aeneas reports an interpreter error at `interp/Interp.ml:629` and reports a missing `Iterator.peekable` field in the Lean model. The partial output was rejected. |
| `uppercase` | Aeneas emits Lean with unknown `ToUppercase`, `Char.to_uppercase`, and `ToUppercase`'s `Display::fmt` declarations as axioms. The shared extractor rejects the file. |
| `capitalize` | Extraction inherits the `lowercase` body failure through its suffix mapping. |
| `str::to_snake_case` | The formatting path reaches the same `transform` failures and additionally exposes an unsupported lifetime constraint in translation of the formatter callback's `FnMut`/ `FnOnce` signatures. |

Reproduce these probes with `bash heck/0.5.0/scripts/probe-release.sh` after
managed setup. The original probe run is `.work/release-probes-J7nDzDi6`; its
local-only archive SHA-256 is
`342d3b0b89fd07d2bc9bae5315502e9fb42930d76be67f3add32e7cf2ccc5509`.
These observations concern this pinned configuration. The alias extraction
succeeds in a separate selection because its blanket bodies call their
supplied trait methods without expanding any concrete conversion.

## Native observations

Native Rust 1.94.1 passed 111 release unit tests, four repository integration
tests, and 16 doc tests for each of the release and adapted inputs.
The independent differential program compared all eight owned and `Display`
conversion families for 19,608 ASCII inputs, 1,112,064 single-scalar inputs,
and 1,000 three-scalar combinations. It also compared output prefixes and
error propagation across write budgets for 15 formatter fixtures. These
finite checks support the separate source review. Formal equivalence between
the two source versions remains open.

## Inputs and local evidence

The published archive SHA-256 is
`2304e00983f87ffb38b55b444b5e3b60a884b5d30c0fca7d82fe33449bbe55ea`.
It matched the [official sparse index](https://index.crates.io/he/ck/heck),
which selected 0.5.0 as the latest non-yanked release on 2026-11-29. The API
metadata endpoint was unavailable. The archive's VCS record names
`070693322aee7c5c7fbee7c9964bf8d7d3a29c96`. The
[source lock](../../../source.lock.json) pins the full unpacked inventory.
The derived source was replayed and checked against the release and the exact
[source patch](source.patch) before and after extraction.

The [tool lock](toolchain.lock.json) pins Aeneas
`be86ab0f1989d04944292b345b24c435be3ad10a` and Charon
`08d7c9d50144bd84848212c24701253585e90d1f`, both unmodified,
extraction Rust `nightly-2026-09-17`, and Lean 4.35.0. The local Cargo context
includes an unused inherited `creusot-std` patch. No Creusot dependency is
selected. Its configuration identity was checked at the beginning and end of
the run.

The [evidence summary](evidence/summary.json) identifies all named audit
entries, and the [archive descriptor](evidence/archive.json) identifies the
complete local-only execution record. The input fingerprint SHA-256 is
`b738d8404e10e65a3d2539a1c1937b9da331127490f25afdc4d16c882f638f74`.
The optional proofs-rs CLI preflight rejected the materialized Lake path
dependency before callable discovery because this profile lacks CLI preparation
wiring. The accepted run is the managed local verification above. No CLI
recording, publication, or upstream submission occurred.
