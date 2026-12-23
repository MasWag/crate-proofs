# data-encoding 2.11.1 — Creusot workspace

- Use unmodified Creusot 0.14.0 (`~/.local/share/creusot-v0.14.0`, hashes in `toolchain.lock.json`) with Rust `nightly-2026-08-03`; keep this activation separate from the Aeneas profiles in `../aeneas/` (never source the Aeneas environment here, and vice versa). Put `/opt/homebrew/opt/rustup/bin` first on `PATH`.
- `src/` is an annotation-only verification fork of selected release items; record every difference in `correspondence.md` and every standard-library model in `assumptions.md`. Never add `trusted` to application code.
- Contracts come from `../aeneas/profiles/default/specification.md` (§5.5 C-SPEC-NEW, C-SPEC-DEFAULT); do not weaken them.
- Run `python3.11 scripts/verify.py` (fresh neutral workspace under /private/tmp, no prover cache); `scripts/probe.sh` records why the unchanged release does not load. Native comparisons are separate evidence.
- No publication, push or upstream contact.
