# glob 0.3.4 Aeneas verification

- Follow the repository Aeneas and Lean verification skill. Use this version's managed profiles (`default`, `adapted`); keep Aeneas/Charon/proofs-rs checkouts unpatched apart from the locked CLI preparation patch.
- Use the checksum-pinned crates.io source in `.work/source`. Keep the Cargo workspace independent. The extraction and native target is `aarch64-apple-darwin`; the crate has no features.
- `default` proves unchanged release bodies (`MatchOptions`). `adapted` proves the add-only rewrite in `aeneas/profiles/adapted/patches/adapted-module.patch` (derived into `.work/adapted` by `scripts/prepare-source.py`); never describe adapted results as release-API proofs.
- Keep the core algorithms explicit in the ledger (`aeneas/profiles/adapted/api-inventory.md`): the parser (`Pattern::new`) and the matcher (`Pattern::matches_with`). Helper or accessor proofs do not establish them.
- The independent specification (`aeneas/profiles/adapted/specification.md`, `GlobSpec.lean`) is frozen; record any change with its reason. Do not weaken it to fit the release; report mismatches as findings.
- Keep specification design, proof implementation and independent review separate.
- Run `bash scripts/setup.sh [--profile adapted]` and `bash scripts/verify.sh --offline [--profile adapted]` with the pinned tool cache. Do not edit files under the version root while a verify run is in progress (they are fingerprinted inputs).
