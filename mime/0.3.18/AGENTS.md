# mime 0.3.18 Aeneas verification

- Follow the repository Aeneas and Lean verification skill. Use this version's managed profiles (`default`, `adapted`) and keep Aeneas and Charon unpatched.
- Use the checksum-pinned crates.io source in `.work/source`; never edit it. Keep the Cargo workspace independent. The target is `aarch64-apple-darwin`; mime has no Cargo features.
- `default` proves unchanged release bodies only. `adapted` proves an add-only byte-level rewrite produced by the recorded patches; its theorems are not release API claims, and release correspondence rests on review plus the differential harness.
- Track the core algorithms separately in the coverage ledger: parsing (`FromStr`), accessors, `Mime`/`Name` comparisons, `Params` iteration and `MimeIter::next`.
- Keep specification design (spec agent), proof implementation and independent review separate. An extracted or natively tested API does not count as proved.
- Run `bash scripts/setup.sh [--profile adapted]` and `bash scripts/verify.sh [--profile adapted] --offline` with Python 3.11+, `PATH=/opt/homebrew/opt/rustup/bin:$PATH` and the pinned tool cache. Do not run raw `lake build`/`lake update` against the shared tool store. Keep runs and restored sources ignored.
