# Record the cesu8 1.1.0 report with Creusot 0.14.0

Use the [isolated Creusot 0.14.0 environment](creusot014-environment.md). The compiler, prelude, registry
models and Why3find are selected by that workspace's audit runner. Keep Cargo
outside any ancestor directory with a local Creusot path patch. Fetch the
workspace lockfile's registry dependencies before enabling offline mode.

Build cargo-proofs 0.5.0 from the proofs-rs source commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb`. Apply the
[cesu8 recording patch](cargo-proofs-0.5.0-cesu8-creusot014.patch) in that checkout.
The patch SHA-256 is
`2013168c3af43857ba229b738d26b37bb27b8ec158494aebe3592c6cb9e4c044`.

```sh
cargo build --locked --manifest-path cli/Cargo.toml
cargo test --locked --manifest-path cli/Cargo.toml --bin cargo-proofs cesu8_tests
```

The adapter accepts only the exact command below for cesu8 1.1.0 on Creusot
0.14.0. It runs the existing audit and reads the native `proof.json` files beside
the generated Coma files for the six public bodies. It requires one fresh audit
that passed, checks the source spans and file hashes, and compares each API’s
saved proof roots with the independently reconstructed roots. The broader audit
also checks the supporting and consumer proofs. The focused recorder tests cover
the command guard and stale, missing, and open proof rejection.

Record from the Creusot package directory with the 0.14 launcher in `PATH`.
Point `CREUSOT_DATA_HOME` and `CESU8_CREUSOT_DATA` at the isolated 0.14 tool
installation. Keep the snapshot clean and reachable from its configured GitHub
remote. Use the same absolute manifest path for recording and publishing.

```sh
cargo proofs run -- bash scripts/verify.sh
```

Inspect the saved SARIF for the exact source revision, successful execution,
six tracked source API paths, and root proof results before uploading the
report and finding.
