# adler 1.0.2 verification workspace

The original registry release is checksum-pinned in `source.lock.json`, restored into ignored `.work/source`. Native Cargo uses the original release library and all release dependencies/features; `verification/harness` is a separate dependency-free default-feature extraction workspace pointing to derived `.work/adapted` source. Only three fixed-size vector helper loops are unrolled in index order; the optimized compute algorithm and public library bytes are unchanged. `scripts/check-adaptation.py` checks this exact boundary.

Run from the repository root:

```sh
bash adler/1.0.2/scripts/setup.sh
bash adler/1.0.2/scripts/verify.sh
```

Setup needs registry/archive and pinned tool caches or network; offline repetition uses `--offline`. A fresh offline checkout additionally needs matching Lake dependency caches through `AENEAS_LAKE_CACHE`. Verification regenerates the model, rebuilds proofs and audits mapped theorem roots. Native unit/differential tests remain separate finite evidence.

See `aeneas/profiles/default/specification.md`, `source-provenance.md`, `toolchain.lock.json`, `theorems.json`, and `proofs.toml`. Aeneas and Charon have no patches; only the pinned proofs-rs report-preparation CLI has disclosed patches. See the [default](https://proofs.rs/report/49) and [no_std](https://proofs.rs/report/50) reports for the two recorded configurations.
