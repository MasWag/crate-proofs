# Scope and specification

The input release is crates.io `const-oid` 0.10.3, archive SHA-256
`be95d4a884358a21a199689323c29e9256b4a1b315e22f183d155422041d3a9a` and release VCS
revision `3c35e972cd4bbaf72c947364fdb964f8f95c3e9a`. The managed proof target is
Apple arm64 with no optional crate features.

## Mathematical observables

- A tail arc is a natural number below 2³². Its canonical width is the smallest
  positive base-128 width that can hold it. Each byte is a successive base-128
  digit in big-endian order, with 128 added to every byte except the final one.
- A root byte is `40 * first + second`, for first at most 2 and second below 40.
  The decoder handles root bytes from 0 through 119. This represents a strict
  subset of the general ASN.1 root rules.
- A decoded tail arc stops on the first byte below 128 and folds low seven-bit
  digits using multiplication by 128 and addition. The fold can accept leading
  zero digits. Initial exhaustion and a missing terminator after consuming
  continuation bytes are distinct outcomes.
- The owned representation has a const-generic backing capacity and an eight-bit
  length field. Success stores its cursor modulo 256. Occupied bytes are the
  prefix of backing storage of length equal to the stored length, when that
  length fits the backing capacity.

## Checked implementation coverage

| Operation | Contract |
| --- | --- |
| `ObjectIdentifier::push_arc` | All represented input states and u32 arcs. Computes canonical width, returns `Length` if insufficient backing capacity, otherwise writes exact canonical octets, preserves every other slot, and stores the length modulo 256. |
| Base-128 width, byte and writer | Width follows the minimal positive power bound. For an in-range byte position and width up to five, returns the exact digit and continuation bit. The recursive writer proof composes these with the actual array updates. |
| `RootArcs` and `Arcs::try_next` | Root packing, quotient and residue, rejection of bytes ≥120, and exact one-step tail decode and cursor update. The contract distinguishes empty input, invalid root, incomplete tail, overflow, exhaustion and the out-of-bounds failure of an inconsistent private raw state. |
| `Arcs::next` | One iterator step, including the adapted panic branch for a decoder error and the existing invalid raw-state failure. |
| `ObjectIdentifier::starts_with` | Both stored lengths fit their respective capacities. Returns true exactly when the other occupied byte list is a prefix. |
| `Buffer::{len,eq,as_bytes}`, `ObjectIdentifier::as_bytes` | Widened stored length, equality of occupied slices when both lengths fit their capacity, and the exact occupied prefix when the stored length fits. |

`Specs.Oid` specifies canonical widths, octets, accepted tails, DER value bytes
and dotted decimal grammar independently of the generated code. Its model-only
compositional theorems are recorded separately in the theorem inventory. The
decoder proves a bridge from its one-step tail result to the accepted tail
grammar. A model theorem about concatenated DER bytes alone does not establish
whole-OID construction or validation.

## Release correspondence and gaps

The extraction source is deterministically derived from the byte-checked release
and a version-local patch. Encoder recursion performs the original loop's byte
write, error handling and increments. Decoder direct indexing and matches
replace equivalent slice and option combinators. The renamed append binding
avoids a generated Lean name collision. The prefix loop records mismatches in a flag and stops before the next index. The public iterator wrapper uses the
same success path and a fixed panic message for decoder errors. The release
`expect` includes error detail in its panic payload.

The dotted parser, constructors, parent, borrowed casts, formatting, ordering,
whole-input validation and optional features remain outside the proved scope.
The original dotted parser's suffix patterns fail the extractor's slice
`PtrMetadata` projection. A local index-traversal probe in the same toolchain
translated the internal byte routine, while `str::as_bytes` at the public entry
emitted an application axiom. There is no parser theorem in the audited model.

The native comparisons exercise the selected release and adapted paths, including
recorded differences from external OID expectations. They are finite execution
evidence. Release equivalence, Rust-to-Lean translation, and the adequacy of the
backend's standard-library models are outside the Lean theorem claims.
