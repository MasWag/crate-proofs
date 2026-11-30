# bitflags 2.13.2 with Creusot

This profile verifies algorithms adapted from the checksum-pinned release using
Creusot 0.14.0 on macOS arm64. Its [specification](specification.md) describes
the independent declaration, iteration, and text contracts.
See the [coverage ledger](coverage.md), [assumptions](assumptions.md),
[release correspondence](correspondence.md), and [results](results.md).

Restore the release with the [version setup](../scripts/setup.sh). Put the
reviewed Creusot 0.14.0 launcher on PATH, set `CREUSOT_DATA_HOME` to the matching
installation, and have the locked Cargo dependencies cached. The
[tool lock](toolchain.lock.json) identifies this installation by hashes.

From this repository, run the following with Python 3.11 and the pinned native
and verifier Rust toolchains installed.

```sh
python3.11 bitflags/2.13.2/creusot/scripts/verify.py
```

The runner copies the workspace into a neutral directory under `/private/tmp`,
checks the selected registry models and release archive, compiles the complete
target inventory, and runs the local provers without proof-cache reuse. Why3find
needs permission to open a local Unix domain socket. The runner saves the
generated Coma and sessions and separately runs the native differential tests.
