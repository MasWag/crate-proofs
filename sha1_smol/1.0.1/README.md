# sha1_smol 1.0.1

This workspace checks SHA-1 contracts of `sha1_smol` against an independent
FIPS 180-4 model in Lean, using Aeneas and Charon at pinned, unmodified
revisions. Version 1.0.1 was the newest non-yanked version on crates.io on
2026-12-14. The archive SHA-256 is
`bbfa15b3dddfee50a0fff136974b3e1bde555604ba463834a7eb7deb6417705d` and its
`.cargo_vcs_info.json` names commit `f9d88bd70e9bd577c7c3afdc6acd0313af605324`,
which was also the upstream default-branch head on that date. The source lock
inventories every archive file; the restored tree stays under `.work/source`.

- [Independent specification](aeneas/profiles/default/specification.md) and its
  Lean model [`Sha1Spec.lean`](aeneas/profiles/default/proofs/Sha1Spec.lean)
- [Public API ledger](aeneas/profiles/default/api-inventory.md)
- Profile results: [default](aeneas/profiles/default/results.md) (unchanged
  release bodies) and [adapted](aeneas/profiles/adapted/results.md)
  (add-only verification rewrite of the bodies the tools cannot translate)
- [Findings](verification/findings/README.md) and their
  [native reproducers](verification/native/README.md)
- [proofs.rs report package](publication/) (prepared, not published)

## Reproduce locally

Use Python 3.11 or newer and the [managed tool prerequisites](../../verification/aeneas-management.md).
On the supported `aarch64-apple-darwin` host, run from this directory:

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
bash scripts/setup.sh
cargo +1.94.1 fetch --locked
bash scripts/verify.sh --offline
bash scripts/verify.sh --offline --profile adapted
```

A previously prepared Lake package cache can be selected with
`AENEAS_LAKE_CACHE`. Verification writes regenerated models, native test
outputs, the theorem audit and before/after input fingerprints under
`.work/runs/`. The Cargo lock keeps an unused Creusot patch entry required by
this checkout's ancestor Cargo configuration; the resolved graph excludes it.
