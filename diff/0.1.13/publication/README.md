# Publishing diff 0.1.13

The Creusot report maps three adapted bodies to their release API names. Read [the correspondence notes](../creusot/correspondence.md) before using these claims. [Aeneas results](../aeneas/profiles/default/results.md) cover helpers and composition only. No public function mapping is available for a separate Aeneas report. Both archives are in [evidence](evidence/).

The custom recorder imports run `run-auciyqi8` of the independent package `diff-creusot`. It checks the original inputs, local tool hashes, generated files, Coma roots, proof trees, Why3 sessions and API mapping. This audit does not rerun solvers. Use the [Creusot instructions](../creusot/README.md) for a fresh proof.

Apply [recorder.patch](recorder.patch) to proofs-rs commit `9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with git apply. Build from its cli directory with `cargo build --locked` and prepend its target/debug directory to PATH. On the original host with the recorded tools and paths, run from this publication directory in a clean checkout.

```sh
cd creusot/crate
source ../../../creusot/scripts/env.sh
cargo proofs run -- python3.11 scripts/import-proof-run.py
```

The recorder patch changes neither verifier. The public report uses commit-pinned links derived from creusot-editorial.toml.
