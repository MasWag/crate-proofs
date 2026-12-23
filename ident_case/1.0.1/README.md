# ident_case 1.0.1

This workspace verifies the crates.io release ident_case 1.0.1, the newest version in
the registry on 2026-12-14 (published 2019-03-18). The archive SHA-256 is
`b9e0384b61958566e926dc50660321d12159025e767c18e043daf26b70104c39` and its
`.cargo_vcs_info.json` records commit `bf0d863e3006b40a0d923a81d7b2dd2db1136c2c`.
[source.lock.json](source.lock.json) inventories every archive file; the restored tree
stays under the ignored `.work/source`.

## Profiles

| Profile | Subject | Results |
| --- | --- | --- |
| [default](aeneas/profiles/default/) | Unchanged release bodies of `Default::default`, derived `PartialEq::eq`, derived `Clone::clone` | [results](aeneas/profiles/default/results.md) |
| [adapted](aeneas/profiles/adapted/) | Add-only byte-level restatement of `apply_to_variant`, `apply_to_field` (all seven rules) and `FromStr::from_str` | [results](aeneas/profiles/adapted/results.md) |

A separate [Creusot profile](creusot/README.md) (unmodified Creusot 0.14.0) checks the
unchanged release bodies: it proves `Default::default` and records reproducible blockers for
`apply_to_variant`, `apply_to_field` and `from_str` ([probes](creusot/probes/README.md)).

Aeneas, Charon and the Lean backend are unmodified. The string-processing release bodies
do not translate with them (see the [API ledger](aeneas/profiles/default/api-inventory.md)),
so the `adapted` profile applies [recorded patches](aeneas/profiles/adapted/patches/) that only
add a `pub mod adapted;` line and a new `src/adapted.rs`; no release line changes. Theorems of
that profile are about the restated functions. Their correspondence to the release rests on
native differential tests in `src/adapted.rs`, not on a formal equivalence proof.

The [specification](aeneas/profiles/adapted/specification.md) and its Lean model
[IdentCaseSpec.lean](aeneas/profiles/adapted/proofs/IdentCaseSpec.lean) were written by a
separate specification step before proof work and are not a list of completed proofs.
The [native findings](verification/findings/README.md) record three observations
(IDENTCASE-001 to 003). The [publication package](publication/) is prepared for the official
proofs.rs CLI but has not been recorded or published.

## Reproduce locally

Use Python 3.11 or newer, `/opt/homebrew/opt/rustup/bin` first on `PATH`,
`RUSTUP_AUTO_INSTALL=0`, and the [managed tool prerequisites](../../verification/aeneas-management.md).
On the supported `aarch64-apple-darwin` host, run from this directory:

```sh
bash scripts/setup.sh
bash scripts/verify.sh --offline
bash scripts/verify.sh --offline --profile adapted
```

A previously prepared Lake package cache can be selected with `AENEAS_LAKE_CACHE`.
Verification writes regenerated models, native test outputs, the theorem audit and the
compared input fingerprints under `.work/runs/`. The Cargo lock preserves the release
package; its unused Creusot patch entry accommodates this checkout's ancestor Cargo
configuration and is not part of the resolved graph.
