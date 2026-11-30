# Record bitflags 2.13.2 with Aeneas and Lean

The [recording crate](crate/) contains the checksum-verified release Rust source
and the generated Lean files and proof modules from the
[accepted profile](../aeneas/profiles/default/results.md). Its Cargo manifest
uses direct paths to the same release files. The Lake manifest selects the
same pinned Aeneas revision from its official Git repository. The independent
proofs for the concrete and generic extractions each use their own Lean
environment because their generated namespaces overlap.

Use cargo-proofs 0.5.0 from proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with the
[bitflags recorder patch](cargo-proofs-0.5.0-bitflags.patch).
The patch SHA-256 is `cb415b2b1c340d0cee6eb2ab93ff05787bba9627382ce5eeae6969639be01b40`.
The patch recognizes callable methods in the active compiler expansion,
including trait-default declarations and operators written through the actual
macro's `core` re-export. It retains the explicit module, theorem, and
precondition mappings and does not modify Aeneas, Lean, extraction output or
proof statements. The recorder builds both modules and audits the
transitive axiom closure of the mapped theorems in separate Lean processes.

Build the recorder with `cargo build --locked --manifest-path cli/Cargo.toml`.
Run from `crate/proofs` in the clean, pushed source checkout on
`aarch64-apple-darwin` with the pinned Lean toolchain installed.

```sh
cargo proofs run --manifest-path ../Cargo.toml --features example_generated -- lake build
```

An optional `BITFLAGS_LEAN_PACKAGE_CACHE` can point to a directory with the
pinned Lake dependencies named as in `crate/proofs/lake-manifest.json`.
The recorder checks every cached dependency's Git revision, origin and tracked
working files before linking it into the detached recorder workspace. Lake
still builds the local generated modules and proofs in the detached workspace.

Keep the absolute manifest path stable through recording and submission.
