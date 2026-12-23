# Correspondence with adler32 1.2.0

The reference is the crates.io archive with SHA-256 `aae1277d39aeec15cb388266ecc24b11c80469deae6067e17a1a7aa9e5c1f234`. Its inventory is recorded in [source.lock.json](../source.lock.json). The Creusot workspace adapts `src/lib.rs` from this release. The source comparison below explains how the adaptation corresponds to the release in the reader's input domain. Formal equivalence of the two Rust programs is a separate, unproved proposition.

| Release operation | Creusot target and adaptation |
| --- | --- |
| `adler32<R: Read>` | Add an observation-trait bound for proof. Move the first read and subsequent loop reads to a single loop head. An explicit match propagates each error and the zero arm returns the packed checksum. A positive read feeds the post-call prefix into the rolling state before the next call. Both implementations initialize one 5552-byte array to zero and reuse it. |
| `RollingAdler32::new` and `hash` | Construct the seed fields (1,0) directly in place of calling `from_value(1)`. An arithmetic helper performs the release's shift and bitwise OR on the two fields. |
| `RollingAdler32::update` | Retain both modulo operations and their order. The reader establishes the stronger canonical-state precondition used here. |
| `update_buffer` | Retain the length-one fast path, delayed short-slice reduction, 5552-byte block loop, 16-byte groups and scalar tail. Replace the short iterator with an increasing index. Call `do1` for each short or trailing byte in place of the release's two inline additions. The reader can supply at most one full block per call. |
| `do1`, `do2`, `do4`, `do8`, `do16` | Keep the same additions and ordered binary subdivision into adjacent byte ranges. Bind the two child slices to locals; carry a ghost source position and prefix sums to connect the helper contracts. |
| Proof-only material | Logical transcript, stream fold, arithmetic lemmas, call counter, concrete reader witness, proof assertions and state snapshots supply the specifications and proof obligations. |

The native differential suite compiles the archived release and compares both implementations against scripted reads and an independent scalar checksum. Its finite inputs support the source comparison for the observed behaviors. For verified properties of the Aeneas-translated release code, consult the version's [functional contracts](../specification.md) and its separate evidence.
