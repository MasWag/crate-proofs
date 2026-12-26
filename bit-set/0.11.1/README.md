# bit-set 0.11.1

This workspace checks contracts of bit-set 0.11.1 against the published
crates.io source. Version 0.11.1 was the newest non-yanked version on crates.io
when checked on 2026-12-14 (published 2026-07-10). The archive SHA-256 is
`56d87354e4229f54a44f7bf2435906a4656dba36026ab6eaca629a2c436a691c`. The release
archive identifies commit `cd5b4392be151fb507f3bdbf71ce1e73885dbc28` of
contain-rs/bit-vec (workspace member `set`). The source lock inventories every
archive file; the restored tree stays under `.work/source`.

Local Aeneas supplements check the release [count and emptiness methods](aeneas/counts/README.md)
and [subset and superset checks](aeneas/subset/README.md) over five unsigned
word types under explicit primitive and iterator assumptions.
The [shrink proof](aeneas/shrink/README.md) covers the release
`shrink_to_fit` for valid `u32` sets with every member at most
`usize::MAX - 32`. It checks membership and block contents, excluding capacity.
The [joint mutation replay](aeneas/mutation/README.md) also checks the four in-place set operations on valid `u32` sets, including sets with unequal backing lengths.

The dependency bit-vec is used at 0.10.1, the version in the release
`Cargo.lock`. bit-vec 0.10.2 (2026-11-10) changes only `process`/`nand`/`nor`/
`xnor` and `split_off`, none of which bit-set calls. bit-vec bodies are
extracted transparently together with bit-set; see the trust boundary in the
specification.

- [Independent specification](aeneas/profiles/default/specification.md) (frozen; change log at the end)
- [API inventory and coverage ledger](aeneas/profiles/default/api-inventory.md)
- Profile [`default`](aeneas/profiles/default/results.md): unchanged release bodies
- Profile [`adapted`](aeneas/profiles/adapted/results.md): disclosed add-only rewrite (`patches/adapted.patch`), checked natively against the release by a differential test
- Profile [`creusot`](creusot/README.md): Creusot 0.14.0 proofs of an annotated copy of the release bodies (block type `u32`, disclosed adaptations), with its own runner, evidence and [results](creusot/results.md)
- [Findings](verification/findings/README.md) and [native reproducers](verification/native/src/main.rs)
- Publication packages for proofs.rs (prepared, not published): [Aeneas](publication/) and [Creusot](creusot/publication/)

## Reproduce locally

Use Python 3.11 or newer and the [managed tool prerequisites](../../verification/aeneas-management.md).
On the supported `aarch64-apple-darwin` host, run from this directory:

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
bash scripts/setup.sh
bash scripts/setup.sh --profile adapted
cargo +1.94.1 fetch --locked
bash scripts/verify.sh --offline
bash scripts/verify.sh --offline --profile adapted
```

A previously prepared Lake package cache can be selected with
`AENEAS_LAKE_CACHE`. Verification writes the regenerated models, native test
outputs, theorem audit and compared input fingerprints under `.work/runs/`.
`scripts/check-extraction.py <profile>` regenerates one profile's model with the
pinned Charon/Aeneas binaries and compares it byte for byte with the maintained
copy. The Cargo lock preserves the release package versions. Its unused
`creusot-std` patch entry accommodates this checkout's ancestor Cargo config;
the resolved dependency graph excludes that package.
