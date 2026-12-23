# humantime 2.4.0 with Creusot

This workspace is the Creusot profile requested for the humantime items that the adjacent
Aeneas profiles leave open. The parent `AGENTS.md` (Aeneas-only activation) governs the
Aeneas profiles, not this directory. Use the repository Creusot verification and
proof-composition skills. Never source the Aeneas environment here.

- Use unmodified Creusot 0.14.0 and the tool files, Rust toolchains and prelude pinned in
  `toolchain.lock.json`. Do not install or upgrade tools. Run Cargo and the provers only in
  the fresh workspaces under `/private/tmp` that `scripts/verify.py` creates. The repository's
  ancestor `.cargo/config.toml` patches creusot-std to a local path, and that patch must not
  select the model.
- Recheck the release bytes against `../source.lock.json`. `src/` is an annotation-only
  copy. Removing the `// creusot:begin`…`// creusot:end` blocks and the single-line
  `#[cfg_attr(creusot, …)]` attributes must give the release files byte for byte. The runner
  enforces this. Only `src/std_model.rs` is new.
- `scripts/adapt_derives.py` generates the separate **adapted-derive** variant. It replaces
  the listed `#[derive]`s with hand-written expansions that carry contracts. Its claims are
  adapted claims. Correspondence to the release derives rests on the native differential
  check, not on proof. Report it apart from release-body claims.
- Do not trust application code. Keep trusted contracts to the std boundary, each one
  justified in `assumptions.md` against the pinned std source. Do not weaken
  `specification.md` (owned by the specification agent). Record a refuted or unreachable
  contract as such.
- `results.md` is the post-run status page and is not fingerprinted. Every other document,
  source and script is fingerprinted, so a change requires a fresh run.
- Keep specification design, proof implementation and review separate. No login, push,
  publication or upstream contact without explicit authorization.
