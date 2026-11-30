# Native findings for bitflags 2.13.2

- [BITFLAGS-001](BITFLAGS-001.md) records a failure to parse the formatted high bit of a signed flags value.
- [BITFLAGS-002](BITFLAGS-002.md) records a generated name lookup that returns a flag for the empty string.
- [BITFLAGS-003](BITFLAGS-003.md) records evaluation behavior left implicit by the matching macro documentation.

The reproducers run against the unchanged crates.io archive recorded in [source.lock.json](../../source.lock.json), SHA-256 `cb959a9567bb77404c8c4e45395ca013fcd99b3201bb903de486815572b8c468`. The archive SHA-256 is `3ded4057c258ba199e2d26386d3af3780957ecaee6c4ef4041c6b4b8b97c0b06`. Its VCS metadata identifies commit `80ce9b545acb0bd42150695fc351889cac1d8eb4`.

The run used Rust 1.94.1 (`e408947bfd200af42db322daf0fadfe7e26d3bd1`) on macOS 26.6.2 with host and target `aarch64-apple-darwin`, Cargo's dev profile using default overflow checks, and no bitflags features. The [harness lockfile](../repros/Cargo.lock) has SHA-256 `d0b62ed23671108534954627498ae64361db3fd6de6aafcfb57f8afcef18ceda`. The local-only `../../.work/native-findings/rustc.txt` has SHA-256 `a323109dfabfd30645bdf92aa834b93f71294c582ab67b977485d7f355ceba9a`.

## Reproduction command

From the version directory containing `source.lock.json`, with the pinned release materialized in `.work/source` and Rust 1.94.1 installed:

```sh
version_dir="$PWD"
(
    cd /private/tmp
    CARGO_TARGET_DIR="$version_dir/.work/native-findings/target" \
        cargo +1.94.1 run --locked --offline \
        --manifest-path "$version_dir/verification/repros/Cargo.toml" \
        --bin signed_hex
)
```

Use `empty_name` and `match_evaluation` for the other observations. The external working directory avoids the repository ancestor's Cargo patch configuration. Each binary exits zero when it reproduces its recorded behavior.

A scoped search of the upstream issue tracker found related issues [#315](https://github.com/bitflags/bitflags/issues/315), [#452](https://github.com/bitflags/bitflags/issues/452), and [#486](https://github.com/bitflags/bitflags/issues/486). These issues describe distinct behaviors. The scoped search found no match.
