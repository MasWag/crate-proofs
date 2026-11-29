# Record the heck 0.5.0 adaptation with Creusot 0.14.0

Use the pinned Creusot toolchain and Rust target from the [managed workspace](../README.md). The package source contains the materialized Rust adaptation so the recorder can resolve the eight concrete `str` implementations. Before executing any proof, the runner reconstructs the adaptation from the checksum-pinned release and compares every Rust source path and byte. A detached checkout can seed its local release cache from a matching Cargo registry archive. Fetch `heck` 0.5.0 and the other locked registry dependencies before the offline run.

Build cargo-proofs 0.5.0 from proofs-rs commit `9272bb9c36c57f9f0dea6ccb95c435092a84bbcb`. Apply the [heck recorder adapter](cargo-proofs-0.5.0-heck-creusot014.patch) in that isolated checkout. Its SHA-256 is `a61393f2c4f3952f470b1d4e1beb0a8bf9a7a19408b818620f09a090d528f62c`.

```sh
cargo build --locked --manifest-path cli/Cargo.toml
cargo test --locked --manifest-path cli/Cargo.toml --bin cargo-proofs heck_recorder_tests
```

The adapter accepts the exact command below for the annotated heck 0.5.0 Creusot 0.14.0 package. It requires one fresh successful managed run and a closed inventory. For each selected owned method it checks the concrete trait implementation's public path, source bytes and generated declaration span, and matches the selected proof files and their roots against the audit. Other generated targets and the native and differential logs remain part of the managed evidence. The recording includes only compiler and prover logs from the managed run. The report uses the concrete owned implementations as the eight bindings.

Run from the Creusot package with the patched CLI and official Creusot 0.14.0 launcher on `PATH` and the pinned `CREUSOT_DATA_HOME` set. Keep the committed source clean and reachable from the configured GitHub remote. Keep the same absolute manifest and report configuration paths for both recording and publication.

```sh
cargo proofs run -- python3.11 scripts/verify.py
```

Inspect the saved SARIF for the source commit, successful execution, the eight concrete API paths, the unconditional preconditions and the results for their body roots. The executable adapter integrates existing audit results with the recorder; Creusot and its distributed models are unchanged.
