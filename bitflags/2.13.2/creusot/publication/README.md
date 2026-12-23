# Record the bitflags 2.13.2 Creusot proof

Use cargo-proofs 0.5.0 with the [bitflags recorder patch](../../publication/cargo-proofs-0.5.0-bitflags.patch).
The [recording crate](crate/) preserves the exact retained Cargo files, Rust
sources, and native comparison inputs of the audited `bitflags-creusot`
package. The [API map](crate/api-map.json) ties release paths to corresponding
adapted bodies at the recorded source lines. Iterator steps also link their
checked trait refinements. The links in the report point to the adapted source
and its formal contracts. The service's structured Creusot evidence derives
preconditions from explicit `requires` attributes. Items with adapted
interface premises carry their full scope as claim text and link directly to
the annotated source. The mapping identifies counterparts in the release
catalogue. All-input equivalence to the release remains open.

The archive [descriptor](../evidence/archive.json) identifies the local-only
bundle. Set `BITFLAGS_PROOF_ARCHIVE_STORE` to the directory containing the
original content-addressed archive. Set `CREUSOT_DATA_HOME` and `PATH` for the
pinned Creusot 0.14.0 and Why3 installation used in the archived run. From the
recording crate in the clean, pushed source checkout, run:

```sh
cargo proofs run -- python3.11 scripts/import-proof-run.py
```

The importer checks the original archive and manifest, the compiled source,
and the installed tools and models. It reconstructs Why3 root names for every
generated Coma file and checks each closed proof tree against the original
proof JSON and XML. The recorder carries the original compiler and proof logs,
run ID, manifest digest, and audited counts. This is an import of an immutable
SMT run. Keep the absolute manifest path stable through recording and submission.
