# Record the cesu8 Creusot report

The source snapshot contains the cesu8 1.1.0 verification copy and its existing
audit runner. The Rust source, contracts, lockfile, and runner are unchanged
from the local audited workspace. The release correspondence and proof boundaries
are documented in the [results](../README.md).

Use cargo-proofs 0.5.0 from proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with the
[recording patch](cargo-proofs-0.5.0-cesu8.patch), SHA-256
`848e7ac52e8547e4002c317b5c4bf4de4616d1794d9cc6b69aac8ab6c148c28a`.
From an isolated checkout of that commit, apply with `git apply` and build the
CLI using `cargo build --locked --manifest-path cli/Cargo.toml`. The patch
supports the exact command below for this package/version and tool target. It
uses the maintained runner because the installed Creusot launcher passes an
option unsupported by the installed Why3find. The patch directly reads native
Why3find 1.3 JSON in the fresh audited workspace. The runner validates JSON and
XML against reconstructed root obligations, including supporting proofs.

Activate the recorded tool environment and provide the matching local
`creusot-std` path patch through an isolated Cargo configuration. If the checkout
has no ancestor Cargo config with that patch, use a separate `CARGO_HOME` with
the selected patch and available dependency cache. Keep the same configuration
for the detached run. From this snapshot's `cesu8/1.1.0/creusot` package
directory, run the patched CLI as follows:

```sh
cargo proofs run -- bash scripts/verify.sh
```

The recorder requires the clean snapshot commit to be reachable from the
selected GitHub remote. It records the six public conversion and compatibility
contracts with their discovered source spans and fresh public body proof roots.
The broader local audit also checks helper and consumer roots. Review the
recorded SARIF and use the same absolute manifest path for publication.
