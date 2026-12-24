# sha1_smol 1.0.1: Creusot proofs

This workspace complements the [Aeneas profiles](../aeneas/profiles/default/results.md) with Creusot 0.14.0 proofs of the parts of `sha1_smol` 1.0.1 specified in [specification.md](specification.md): the block compression `Sha1State::process` and its SIMD-emulating helpers against `compress_code`, the generic-closure streaming loop `Blocks::input`, the constructors, finalization in `Sha1::digest` and `Digest::bytes`. The target is `aarch64-apple-darwin` with no optional features.

- [Release correspondence and adaptations](correspondence.md)
- [Trusted standard-library models](assumptions.md)
- [Results and per-contract status](results.md) (post-run status page)
- [Expected generated targets](targets.json), [tool lock](toolchain.lock.json)
- [Native comparison harness](native/comparison.rs)

## Reproduce

With Python 3.11, the pinned Creusot install at `~/.local/share/creusot-v0.14.0`, the Rust toolchains `nightly-2026-08-03` and `1.94.1`, and the release restored to `../.work/source` by the version setup:

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
python3.11 scripts/verify.py
```

The runner prints the run directory under `.work/runs/` and writes `result.json` there. Formal proof results and the native differential comparison are reported separately.
