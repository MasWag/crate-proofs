# Borrowed iterator recording

From bit-vec/0.10.2, run the managed replay with the pinned tools and warm cache.

```sh
bash scripts/setup.sh --profile iter --offline
bash scripts/verify.sh --profile iter --offline
```

The standalone package places the generated aarch64-apple-darwin BitVecIter.lean at the Lean source root. IterSpecs and the IterProofs modules are unchanged. To audit the mappings from the version directory, copy the package to a fresh directory and build it.

```sh
work=$(mktemp -d)
cp -R publication/recordings/iter/proofs "$work/proofs"
(cd "$work/proofs" && lake build)
python3.12 ../../verification/check-recording.py publication/recordings/iter --build "$work/proofs"
```

For recording, follow the [recorder instructions](../../../../../verification/aeneas-recorder.md) in a clean, pushed checkout. From this directory run

```sh
cd proofs
cargo +1.94.1 proofs run --manifest-path ../../../Cargo.toml --proofs-config recordings/iter/proofs.toml -- lake build
```
