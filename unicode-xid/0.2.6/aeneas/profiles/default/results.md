# Verification results: unicode-xid 0.2.6, default profile

## Local replay on 2026-12-23

The isolated offline run `default-82zejjh_` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 1 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-82zejjh_/result.json`
(SHA-256 `c524fc708948dfcd573f596004309e04e744767c61ce24d4914a4e34fd41a2c5`).

## Earlier evidence

Accepted: managed run `default-6173nvjn` passed on 2026-12-15 JST on `aarch64-apple-darwin` (`scripts/verify.sh --offline`, unmodified runner, all checks enabled, default features). It covered native tests (4 unit, 2 exhaustive in debug and release, 1 doctest, `no_std` reproducer), byte-identical regeneration of `UnicodeXid.lean`, `lake clean` + build, and the audit of 1 theorem; the audit allows only `propext`, `Classical.choice` and `Quot.sound`. Input fingerprints were identical before and after. History: earlier preflight runs (e.g. `default-kyc33qft`, 2026-12-14) used a relaxed tool-origin URL check while the shared Aeneas checkout's remote URL had been rewritten by another process; they are not acceptance evidence.

| Subject | Theorem (module) | Guarantee |
| --- | --- | --- |
| Release `tables::UNICODE_VERSION` (re-exported `UNICODE_VERSION`) | `unicode_xid.proofs.unicode_version_spec` (`Proofs.Version`) | Contract D1: the generated constant, read as naturals, is `(16, 0, 0)` |

The model is extracted from the unchanged release with unmodified Aeneas
`be86ab0f1989d04944292b345b24c435be3ad10a` and Charon
`08d7c9d50144bd84848212c24701253585e90d1f` (extraction Rust `nightly-2026-09-17`,
Lean 4.35.0). The audit allows only `propext`, `Classical.choice` and `Quot.sound`.
D1 is not recordable on proofs.rs because the CLI discovers callables only. The
release classifier bodies do not extract with these tools and are not claimed here;
see the [adapted results](../adapted/results.md).

## Native evidence (separate from proof)

Rust 1.94.1: the crate's 4 unit tests, its 2 exhaustive no-panic tests (debug and
release) and 1 doctest pass. [no-std-feature.sh](../../../verification/native/no-std-feature.sh)
builds the unchanged library for `riscv64gc-unknown-none-elf` (nightly-2026-09-17) with
and without the `no_std` feature; both succeed, reproducing finding
[UNICODE-XID-001](../../../verification/findings/UNICODE-XID-001.md).

## Reproduction

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
bash unicode-xid/0.2.6/scripts/verify.sh --offline
```
