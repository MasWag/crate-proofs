# humantime 2.4.0

This workspace checks selected contracts of the newest humantime release against its
published crates.io source. Version 2.4.0 (published 2026-07-02) was the newest
non-yanked version on crates.io when checked on 2026-12-14. The archive SHA-256 is
`15cdd26707701c53297e2fa6afb323d55fbc1d0810c3aec078ae3ef0424c3c15`; its
`.cargo_vcs_info.json` names upstream commit `fc092817fa8689298eaac28ff49bd8bede4ff605`.
The [source lock](source.lock.json) inventories every archive file; the restored tree
stays in the ignored `.work/source`.

Two managed Aeneas profiles exist:

- [`default`](aeneas/profiles/default/results.md) translates release bodies unchanged. Only
  the derived `PartialEq`/`Clone` of `TimestampError` and the private `is_leap_year` extract
  without axioms.
- [`adapted`](aeneas/profiles/adapted/results.md) translates add-only byte-slice rewrites of
  the duration parser, both RFC 3339 parsers and the RFC 3339 formatter's
  seconds-to-civil-date body. The rewrites are produced from the release by the recorded
  [patches](aeneas/profiles/adapted/patches); their correspondence to the release rests on
  review and a native differential test, not on proof.

See the [adapted specification](aeneas/profiles/adapted/specification.md), the
[API inventory](aeneas/profiles/adapted/api-inventory.md), the
[native findings](verification/findings/README.md) and the prepared, unpublished
[proofs.rs report package](publication/proofs.toml).

## Reproduce locally

Use Python 3.11 or newer, `PATH=/opt/homebrew/opt/rustup/bin:$PATH`, the shared managed
tool cache and the [management guide](../../verification/aeneas-management.md). On an
`aarch64-apple-darwin` host, from this directory:

```sh
bash scripts/setup.sh --profile default
bash scripts/verify.sh --offline --profile default
bash scripts/setup.sh --profile adapted
bash scripts/verify.sh --offline --profile adapted
```

`AENEAS_LAKE_CACHE` may point at a prepared Lake package directory with the locked
Mathlib revision; the runner checks its revisions and sources. The Cargo lock preserves
the release dependency versions; its unused `creusot-std` patch entry accommodates the
repository's ancestor Cargo configuration and does not change the resolved graph.
