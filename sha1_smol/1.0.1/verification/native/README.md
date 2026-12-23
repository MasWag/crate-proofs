# Native reproducers for sha1_smol 1.0.1

These crates exercise the unchanged crates.io release restored at
`../../.work/source` (see [`../../source.lock.json`](../../source.lock.json)).
They are native tests, not formal proofs. The findings, digests and recorded
results are in [`../findings/README.md`](../findings/README.md).

| Crate | Purpose | Features of `sha1_smol` |
| --- | --- | --- |
| this directory | tests for SHA1-002, SHA1-003 and SHA1-004 | `serde` (plus `serde_json`) |
| [`alloc-probe`](alloc-probe) | build probe for SHA1-001 | `alloc` only |

Each crate has its own empty `[workspace]` and lockfile. The tests assert the
observed deviating behavior, so a passing test means the behavior was
reproduced. A failing test means the behavior was not reproduced.

## Prerequisites

- The release source is restored at `.work/source` (`bash scripts/setup.sh`
  from the version root).
- Rust 1.94.1 is installed, `/opt/homebrew/opt/rustup/bin` is first on
  `PATH`, and `RUSTUP_AUTO_INSTALL=0` is set.
- Dependencies are in the local Cargo registry cache, because the commands use
  `--offline`.

## Run

Run from `/private/tmp`, outside the repository, so the repository's root
`.cargo/config.toml` is not inherited. Build output goes to the version's
ignored `.work/`.

```sh
target="$(pwd)"  # run this line from the version root, then:
cd /private/tmp

# SHA1-002..004: expect exit 0 with 3 passed, in both profiles.
cargo +1.94.1 test --locked --offline --manifest-path "$target/verification/native/Cargo.toml" --target-dir "$target/.work/native"
cargo +1.94.1 test --release --locked --offline --manifest-path "$target/verification/native/Cargo.toml" --target-dir "$target/.work/native"

# SHA1-001: expect exit 101 with E0433 at lib.rs:183 and 184 and E0599 at lib.rs:185.
cargo +1.94.1 build --offline --manifest-path "$target/verification/native/alloc-probe/Cargo.toml" --target-dir "$target/.work/alloc-probe"
```

For a control, copy `alloc-probe` under `.work/`, change its feature list to
`["std"]` and adjust the `path`. That copy builds, and its `main` exits 0.
