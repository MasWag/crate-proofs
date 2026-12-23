# data-encoding 2.11.1 (Aeneas + Lean)

Verification of the crates.io release `data-encoding 2.11.1` (archive SHA-256
`4583a4551df46e2792f82ceeac45e850d2e2d5debba0b91f102385cda5b11f06`, pinned in
[source.lock.json](source.lock.json) and restored unchanged to ignored `.work/source`).

| Path | Content |
| --- | --- |
| [aeneas/profiles/default](aeneas/profiles/default) | Release bodies: `Character` predicates, `bit_width`, `encode_align`, derived `PartialEq`/`Clone`; [specification](aeneas/profiles/default/specification.md), [API inventory](aeneas/profiles/default/api-inventory.md), [results](aeneas/profiles/default/results.md) |
| [aeneas/profiles/adapted](aeneas/profiles/adapted) | Disclosed add-only value-parameter rewrite of the encode/decode chain ([src/adapted.rs](aeneas/profiles/adapted/src/adapted.rs)); encoder and length contracts; [specification](aeneas/profiles/adapted/specification.md), [results](aeneas/profiles/adapted/results.md) |
| [verification/findings](verification/findings) | DE-001 … DE-005 with native reproductions and issue drafts |
| [verification/native](verification/native) | Native reproducer harness |
| [publication](publication) | proofs.rs report package for the default profile (not published) |

Pins: Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`, Charon `08d7c9d50144bd84848212c24701253585e90d1f`,
proofs-rs `2446bcad7d492be2d2036629e5dc94d186a23213` (with the repository's recorded preparation
patch), Lean 4.35.0, extraction Rust `nightly-2026-09-17`, native Rust 1.94.1, target
`aarch64-apple-darwin`, `--no-default-features` for extraction. No tool checkout is patched.

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
export AENEAS_LAKE_CACHE=<prepared Lake package cache>   # e.g. a populated .lake/packages
bash scripts/setup.sh && bash scripts/setup.sh --profile adapted
bash scripts/verify.sh --offline
bash scripts/verify.sh --offline --profile adapted
```

Extraction is reproduced by the version-local [scripts/check-extraction.py](scripts/check-extraction.py)
(aeneas preset, default sysroot, optimized MIR, `-max-recdepth 16384` so that the 514-byte constant
tables elaborate). Native tests (crate doctests, reproducers, differential test) are separate from
formal proof.
