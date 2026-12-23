# bit-set 0.11.1 Creusot profile

- Independent of the Aeneas + Lean profile in `../aeneas`; do not mix toolchain activations. Use the Creusot 0.14.0 install at `~/.local/share/creusot-v0.14.0` (`scripts/env.sh`, `toolchain.lock.json`); never `~/.cargo/bin/cargo-creusot`.
- Run `python3.11 scripts/verify.py` (Homebrew rustup first on `PATH`). It stages a fresh neutral workspace under `/private/tmp` (the repository's ancestor `.cargo/config.toml` patches creusot-std) and keeps runs under the ignored `.work/runs/`.
- The frozen specification is `../aeneas/profiles/default/specification.md`. `specification.md` maps it to Pearlite and lists every difference; never weaken a contract.
- `src/` holds the release bodies (bit-set 0.11.1, bit-vec 0.10.1 items) changed only by annotations (`//@`, `//@{ … //@}`), glue (`//~G`, `//~X`) and the adaptations in `correspondence.md` (`//~A<n>`, `//~M`). `scripts/vendor.py check` must pass. No application code may be `trusted`; std models live only in `src/bit_vec/std_models.rs` and `assumptions.md`.
- Report formal proof, the vendored-body correspondence check and the native differential test (`tests/differential.rs`) separately. Status lives in `results.md` only.
- No login, push or publication without explicit permission.
