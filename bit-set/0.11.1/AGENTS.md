# bit-set 0.11.1 Aeneas verification

- Follow the repository Aeneas and Lean verification skill. Use this version's managed profiles and keep tool checkouts unpatched apart from the locked proofs-rs CLI preparation patch.
- Use the checksum-pinned crates.io source in `.work/source` and bit-vec 0.10.1 from the release `Cargo.lock`. Keep the Cargo workspace independent. Extraction targets `aarch64-apple-darwin` with `--no-default-features`; native tests use default features and all features.
- Profile `default` proves unchanged release bodies only. Profile `adapted` proves the disclosed add-only rewrite in `aeneas/profiles/adapted/patches/adapted.patch`; its correspondence to the release is a native differential test, never a proof. Track the core algorithms (`other_op` block loop, `BlockIter::next`/`count`, `TwoBitPositions`, `is_subset`, `count`, `shrink_to_fit`, `insert` via `grow`/`set`) separately in the coverage ledger.
- `specification.md` (profile `default`) is frozen. Record every change in its change log with a reason, and never weaken a contract. Theorems use the trusted `LawfulU32` premise (T5) and the T1–T4 premises listed there.
- Keep specification design, proof implementation and independent review separate. An extracted or natively tested API does not count as proved.
- Run `bash scripts/setup.sh` and `bash scripts/verify.sh --offline` (and `--profile adapted`) with Python 3.11+, `PATH=/opt/homebrew/opt/rustup/bin:$PATH` and the pinned tool cache. Keep investigation runs and restored sources under ignored `.work/`.
- The `creusot/` directory is a separate Creusot 0.14.0 profile with its own AGENTS.md, toolchain lock and runner (`python3.11 creusot/scripts/verify.py`). Never mix its activation (`creusot/scripts/env.sh`) with the Aeneas environment.
