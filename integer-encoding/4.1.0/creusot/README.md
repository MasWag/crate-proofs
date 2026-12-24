# VarInt slice decoder proofs

Run `python3.11 -B scripts/verify.py` from this directory on macOS arm64 with the locked Rust toolchains, Creusot 0.14.0 and the locked Cargo dependencies cached. The default installation directory is `~/.local/share/creusot-v0.14.0`. Set `CREUSOT_DATA_HOME` to the corresponding data directory for another installation. Start with a fresh shell rather than sourcing the adjacent Lean environment.

The verifier uses an isolated temporary Cargo workspace and checks the [annotated module](src/varint.rs) against the [release module](../aeneas/upstream/src/varint.rs). The version and source inventory come from the adjacent [source lock](../aeneas/source.lock.json). Only the reviewed lines marked `// proof` are additions. The release module supplies the actual loop, macro expansion and call paths. The separate [specification module](src/spec.rs) supplies logic, lemmas and standard conversion contracts.

[Assumptions and specification](assumptions.md) explain how the bit contract represents permissive unsigned varints and signed ZigZag values. The central proof uses the loop invariant that the consumed bytes all have their high bits set, the shift equals seven times their count and exactly the payload bits have reached the accumulator. The tenth iteration must terminate, ignoring any suffix and checking that at most one payload bit is present.

The runner derives roots from new Coma files, compares them with [the expected inventory](targets.json), and checks proof trees and Why3 sessions. It also runs [arithmetic oracle tests](tests/prefix.rs) in debug and release. Inspect the [results and exclusions](results.md) separately from the target inventory.
