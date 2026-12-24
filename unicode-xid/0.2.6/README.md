# unicode-xid 0.2.6 — Aeneas verification

This workspace verifies the latest crates.io release of `unicode-xid` (0.2.6, published
2024-09-19; selected on 2026-12-14). The [source lock](source.lock.json) pins the archive
(SHA-256 `ebc1c04c71510c7f702b52b7c350734c9ff1295c464a03335b00bb84fc54f853`, upstream
commit `5d50587f19713cd35f1f48e5d4d011aa9c54dbff`) and its complete file inventory. The
release classifies characters by the Unicode 16.0.0 `XID_Start` and `XID_Continue`
properties.

| Profile | Extraction input | Result |
| --- | --- | --- |
| [default](aeneas/profiles/default/results.md) | unchanged release | `UNICODE_VERSION = (16, 0, 0)`; crate tests; `no_std` reproducer |
| [scalar](aeneas/profiles/scalar/results.md) | unchanged release with character types and literals normalized in Charon LLBC | both classifiers against Unicode 16.0.0, checked comparison and table correspondence, native census |
| [adapted](aeneas/profiles/adapted/results.md) | release + add-only numeric transcription | both classifiers equal Unicode 16.0.0 membership for every `u32`; native census |

The [adapted specification](aeneas/profiles/adapted/specification.md) and its Lean
[contracts](aeneas/profiles/adapted/proofs/Spec/Contracts.lean) were written before the
proofs, from the Unicode Character Database rather than the crate's tables. The
[API inventory](aeneas/profiles/adapted/api-inventory.md) is the coverage ledger.

The [scalar profile](aeneas/profiles/scalar/specification.md) keeps the original
Rust and both static tables. The pinned Aeneas backend rejects character ordering
and non-ASCII literals, so the profile applies a checked structural conversion
of character types and literals to scalar numbers in a separate copy of the
extracted LLBC. Lean verifies the comparator, the ordering required by the
standard-library search model, and the two classifiers. Trust includes the
translation and the standard-library search contract for the observed
`is_ok` result.

The earlier [numeric transcription](aeneas/profiles/adapted/adapted.rs.in)
is a distinct model. The scalar profile proves that both generated models
give the same result on every `u32`. The [recording package](scalar-publication/) maps the two classifier theorems separately from the managed profile.

Run from the repository root with the shared tool cache prepared:

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
bash unicode-xid/0.2.6/scripts/setup.sh --offline
bash unicode-xid/0.2.6/scripts/verify.sh --offline
bash unicode-xid/0.2.6/scripts/setup.sh --offline --profile adapted
bash unicode-xid/0.2.6/scripts/verify.sh --offline --profile adapted
bash unicode-xid/0.2.6/scripts/setup.sh --offline --profile scalar
bash unicode-xid/0.2.6/scripts/verify.sh --offline --profile scalar
```

The adapted and scalar profiles additionally need `.work/unicode-reference/DerivedCoreProperties.txt`
(Unicode 16.0.0, SHA-256 `39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd`)
and a Lake package cache (`AENEAS_LAKE_CACHE`).
