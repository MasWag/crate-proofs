# sha1_smol 1.0.1 Creusot workspace

- Use the repository Creusot skill with the registered Creusot 0.14.0 install (`toolchain.lock.json`) and only the Creusot activation in `scripts/env.sh`; never source the Aeneas environment here.
- `specification.md` is owned by the specification role and frozen. Proof implementers must not weaken it; record any departure or blocker in `results.md`.
- `src/` is an annotated copy of the release `lib.rs`/`simd.rs`. Executable changes are limited to the specification's adaptations A1–A3 and to `cfg(not(creusot))` exclusions; each is listed with release line numbers in `correspondence.md`. Trusted items may only be standard-library models in `src/models.rs`, ledgered in `assumptions.md`. Never mark application code `#[trusted]`.
- Run `python3.11 scripts/verify.py` (wrapped in the shared heavy-command semaphore when other agents are active). It stages a workspace under `/private/tmp` outside the repository Cargo configuration, matches the generated targets against `targets.json`, proves with Why3find (`-j 2`, no cache) and runs the native comparison. Runs are kept under ignored `.work/runs/`.
- `results.md` is the post-run status page and is not fingerprinted; all other inputs are. Do not publish, push or file upstream issues without explicit authorization.
