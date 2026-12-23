# ident_case 1.0.1 — Creusot profile

- Use the repository Creusot verification and proof-composition skills. This workspace is independent of the Aeneas profiles; never activate the Aeneas toolchain here, and use the unmodified Creusot 0.14.0 release (`toolchain.lock.json`) with Rust `nightly-2026-08-03`.
- The subject is the unchanged crates.io release (`../source.lock.json`) plus the add-only `source.patch` (a `cfg(creusot)` `extern crate`/`use`, attributes, `cfg(not(creusot))` exclusions of three blocked items, and comments; the runner rejects any removed or changed release line). Stage it in a fresh neutral directory outside the repository; the ancestor Cargo config must not select a different `creusot-std`.
- Do not trust application code or weaken contracts. Contracts restate the frozen specification (`../aeneas/profiles/adapted/specification.md`, D1). Record every generated target in `targets.json` as `closed` (claim), `no-claim` or `open` with a reason.
- `apply_to_variant`, `apply_to_field` and `FromStr::from_str` are excluded from the proof build because Creusot 0.14 cannot translate their unchanged bodies; keep the reproducible probes in `probes/` and rerun them with `scripts/probe-blockers.py`.
- Native tests are separate evidence. Do not log in, push, publish or contact upstream.
