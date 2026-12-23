# bit-set 0.11.1 — Creusot profile

Second, independent verification profile for bit-set 0.11.1 (the first is the
Aeneas + Lean profile in `../aeneas`). It proves Pearlite contracts that express
the frozen specification `../aeneas/profiles/default/specification.md` over the
release bodies of bit-set and of the bit-vec 0.10.1 items they call, vendored
into one crate and instantiated at the default block type `u32`.

| File | Content |
| --- | --- |
| `specification.md` | Pearlite model and contracts mapped to C1–C36, changes relative to the frozen text |
| `assumptions.md` | trusted std models (S1–S5), creusot-std specifications relied on, premises T1–T5 |
| `correspondence.md` | vendored layout, adaptations A0–A5/M, differential-test scope |
| `results.md` | post-run status: run id, roots, per-method table, blockers |
| `src/` | verified crate (`bit_set`), `src/bit_vec/` = vendored bit-vec |
| `tests/differential.rs` | native comparison against the released `bit-set` 0.11.1 |
| `scripts/verify.py` | fresh-workspace runner (tool lock, compile, prove, native stage, fingerprints) |
| `scripts/vendor.py`, `scripts/vendor.json` | release-correspondence check of the vendored bodies |
| `targets.json` | expected proof roots per generated Coma module |
| `toolchain.lock.json` | Creusot 0.14.0 / Why3 / prover / prelude hashes (same install as clap_lex 1.1.2) |
| `evidence/` | `summary.json` (run manifest digest) and `archive.json` (local run directory) |

Run: `PATH=/opt/homebrew/opt/rustup/bin:$PATH python3.11 scripts/verify.py`.
