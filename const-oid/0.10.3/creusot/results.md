# Creusot results for const-oid 0.10.3

On 2026-12-13, Creusot 0.14.0 on aarch64-apple-darwin closed **136 of 136
root obligations in 47 Coma modules** for the adapted core with no optional
crate features. Run `run-yf4nnjm0` used fresh compilation and no proof cache.
The [summary](evidence/summary.json) records the [inventory](targets.json),
tool versions, source hashes and log digests. Every root was checked against
the generated goals, Why3find trees and Why3 XML sessions. Input fingerprints
matched before and after verification. Full logs and sessions remain local
under `.work/runs/run-yf4nnjm0`.

## Checked behavior

| Path | Result and domain |
| --- | --- |
| Dotted input | `new` and `FromStr` implement the specified decimal scan, first error and encoded result. `new_unwrap` requires the absence of a parse error. The public string boundary uses an external UTF-8 byte-view contract. |
| Arc encoding | `from_arc_slice` covers finite slices. The encoder checks root bounds, writes canonical tail octets and handles capacity and stored-length narrowing. `push_arc` requires positive capacity and an in-bounds stored length. |
| Binary validation | The borrowed adapter checks the entire input, preserves accepted bytes and reports the first decoding error. Owned `from_bytes` and `from_bytes_sized` check validation before capacity, retained storage, zero padding and length modulo 256. |
| Access and conversion | Both byte-slice `TryFrom` and `AsRef` paths and owned and borrowed byte views are checked. For validated bytes, `arc` gives the indexed value or absence and `len` counts arcs subject to the machine-size bound. |
| Parent | On a valid occupied prefix, `parent` returns none for a root pair and otherwise re-encodes all but the final arc. The canonical width bound ensures the output fits. |

The [front-end probe](../verification/creusot-probe.md) distinguishes missing
translation support and models from the [release findings](../verification/findings/).
The [checked witness](src/witnesses.rs) confirms acceptance of `2A 80 00`
(OID-001). The sized constructor contract captures the wrap at 256 bytes
(OID-002). These properties describe the existing behavior. The work did not
change either verifier or the release.

## Limits and native evidence

See [correspondence and assumptions](correspondence.md) for the mapping of
release bodies to the adapted source and [specification](specification.md).
The original unsafe reference cast, generic iterator plumbing, formatting,
ordering, hashing, optional features, invalid-input panic behavior and
bounded-stack safety remain outside this run. The stored-length invariant
alone cannot justify calling parent after a wrap. All-input equivalence to
the published source and formal equivalence of the Lean and Pearlite
specifications remain open.

Rust 1.94.1 passed the 30 upstream tests including doctests separately.
The [differential suite](native/comparison.rs) passed all four groups in
both debug and optimized builds against the checksum-pinned release. It
includes all 65,536 two-byte inputs, 19,530 short strings over a five-symbol
alphabet, capacity and overflow boundaries, and parent normalization.
These are finite comparisons.

Astra prepared the behavioral specification and differential checks. Sol
implemented the annotated Rust bodies and their Pearlite contracts. The
primary reviewed the release correspondence, generated obligations,
trust boundaries and evidence. Astra independently checked the final
sessions and hashes.
