# anstyle-parse 1.0.1 — Creusot workspace

- Follow the repository Creusot skill. Use Creusot 0.14.0 (`scripts/env.sh`, pinned by `toolchain.lock.json`); never source an Aeneas environment here.
- `specification.md` is written by the specification role and is frozen for the proof implementer. Restate contracts in valid Pearlite without weakening them; report a mis-stated contract instead of changing it. `probes/` is read-only evidence.
- `src/` is the release source (`../.work/source`, pinned by `../source.lock.json`) plus utf8parse 0.2.2 (embedded as `src/utf8parse/`, pinned by the release `Cargo.lock` checksum) with marked, enumerated additions only. Mark every addition with `// @creusot` or a `// @creusot-begin`/`// @creusot-end` block, and every disclosed replacement with `// @creusot-replaces ORIGINAL`. `scripts/check-correspondence.py` must pass, and `correspondence.md` must list each change.
- Compile and prove only in a fresh workspace outside the repository (the repository root `.cargo/config.toml` patch must not apply). Run `python3.11 scripts/verify.py` through the shared heavy-command wrapper. Keep runs under `.work/runs/`.
- No application function may be `trusted`. Standard-library contracts live in `src/std_model.rs` and are ledgered in `assumptions.md`. `osc_dispatch` is the only `no_translate` item; it carries no contract and its callers are not claimed.
- `targets.json` lists the claimed modules and their expected root goals, and every excluded module with its reason. `results.md` holds post-run status only; it is not fingerprinted.
- Report native comparison results separately from formal proof. No login, push or publication without explicit authorization.
