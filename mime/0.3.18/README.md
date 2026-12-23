# mime 0.3.18

This workspace checks selected contracts against the published crates.io source.
Version 0.3.18 was the newest non-yanked version in the crates.io index checked on
2026-12-14 (published 2026-11-05). The archive SHA-256 is
`d5848f5a9e8117cf94f2f90faac24a87ff81600ff8628c1e3deaab572e76bfa1`, and the archive
identifies upstream commit `89e3ef41c4b890a68a6ec002980ab14bff61d3d8`. The
[source lock](source.lock.json) inventories every archive file; the restored tree stays
under `.work/source`. The [registry record](verification/registry-release.json) was copied
from the index.

- `default` profile: unchanged release bodies — [specification](aeneas/profiles/default/specification.md),
  [results](aeneas/profiles/default/results.md).
- `adapted` profile: add-only byte-level rewrite of the parser and comparisons —
  [specification](aeneas/profiles/adapted/specification.md), [results](aeneas/profiles/adapted/results.md),
  [specification model and notes](aeneas/profiles/adapted/spec-draft/).
- [Public API inventory](aeneas/profiles/adapted/api-inventory.md) and
  [native findings](verification/findings/README.md).
- [proofs.rs publication package](publication/) (prepared, not published).

Tools: Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a` and Charon
`08d7c9d50144bd84848212c24701253585e90d1f` (unmodified), Lean 4.35.0, extraction Rust
`nightly-2026-09-17`, native Rust 1.94.1, proofs-rs `2446bcad7d492be2d2036629e5dc94d186a23213`
with the repository's recorded CLI preparation patch (see the profiles' `toolchain.lock.json`).

## Reproduce locally

Use Python 3.11 or newer and the [managed tool prerequisites](../../verification/aeneas-management.md).
On the supported `aarch64-apple-darwin` host, from this directory:

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH
bash scripts/setup.sh
bash scripts/setup.sh --profile adapted
bash scripts/verify.sh --offline
bash scripts/verify.sh --profile adapted --offline
```

A prepared Lake package cache can be selected with `AENEAS_LAKE_CACHE`. The adapted
profile regenerates `.work/adapted` from the release and the recorded patches and runs the
release-vs-adapted differential harness. The Cargo lock preserves the release package; its
unused Creusot patch entry accommodates this checkout's ancestor Cargo configuration.
