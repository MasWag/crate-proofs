# CRC stage2 verification

## Sixteen-lane constructors (2026-12-25)

Offline run `stage2-_6uy9noi` passed on `aarch64-apple-darwin`. Stage2 now
has **846 named Lean theorems** and **90 public mappings**. Combining
stage2 with the 21 default mappings covers **111 of 171** built-in callable
instances, including all 15 specializations each of `new`, `checksum` and
`Digest::update`. The 60 instances of `clone` and `clone_from` for `Crc`
and `Digest` are outside these two profiles.

The five new `CrcSliceConstructorN.new_table16` proofs establish that the
generated `Crc::new` succeeds, preserves the algorithm and constructs a cache
satisfying the exact coherence predicate required by the message proofs.
They assume a width from 1 to the storage width and a polynomial fitting in
that width. They allow both reflection flags and arbitrary `init` and
`xorout`. The message methods retain their own preconditions.

The first loop fills row zero using the release polynomial kernel. The
nested loops then preserve row zero, every completed column and all
completed entries in the current column. The resulting row at index `k`
encodes the one-byte transition from zero followed by `k` zero bytes.
The proof concerns the cache at construction. Replacing the public
algorithm field can still invalidate it.

Fresh release extraction and model comparison, normalization checks, the
clean Lean build, the transitive axiom audit and the mapping checks passed.
All 39 new theorem roots passed under the same three permitted axioms.
Native debug, release, upstream and documentation tests passed separately.
The local run directory is `.work/runs/stage2-_6uy9noi`. The before and after
input fingerprints matched. The following SHA-256 digests identify the
local evidence. No new recording or publication was performed.

- `result.json` — `a3e66de759b0e0ad64ad58a9aba7522a45b923478d98f2f213ed310b18326daf`
- `inputs-before.json` and `inputs-after.json` — `3cbb24a7d2ddb95fe8b59ce6b97409825c4542e1349abff5ace36451c13c5db0`

## Sixteen-lane checksum and update (2026-12-24)

The offline managed run `stage2-1evx4h0v` passed on `aarch64-apple-darwin`.
At that point the [inventory](theorems.json) covered **807 named Lean theorems**
and **85 stage2 public contracts**. Together with 21 default contracts,
the [coverage ledger](config/coverage.json) counted **106 of 171** built-in
callable instances. The ten new `Table<16>` contracts bring canonical
`checksum` and `Digest::update` coverage to 15 of 15 instances each.
The 65 remaining instances at that time were five `Table<16>` constructors and 60
`Crc` or `Digest` clone and clone_from methods.

The new proofs check the generated 16-byte loop and remainder loop on the
unchanged release. They establish success and agreement with the reference
CRC model for both reflection settings and every CRC width `w` from one
through the storage width. The current polynomial must fit in `w` bits.
Checksum also requires bounded `init` and `xorout`. Update starts with any
correctly encoded register and preserves the digest's CRC object.

- The cache must describe the current algorithm. Row zero encodes the
  one-byte transition from zero. Row `k` gives the result after another
  `k` zero bytes. For `u8`, this is expressed as `k + 1` applications of
  row zero. For wider words, [SliceWide](proofs/Stage2Proofs/SliceWide.lean)
  relates polynomial iteration on the aligned input byte to the reference
  transition. The cache condition is a premise. Replacing the public
  algorithm field can invalidate it.
- The generated loop evaluates `i + 16` even at the last guard.
  Each public statement explicitly requires `bytes.len() + 16 <= usize::MAX`
  in mathematical integers. This guarantees representability of the
  lookahead at every position, including on an empty remainder.

Fresh extraction, comparison against the maintained models, normalization
checks, clean Lean build, transitive axiom audit and local mapping checks
passed. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.
Separately, native debug (7), release (7), upstream (6 and 5) and doc (2)
tests passed. Before and after input fingerprints match. Local artifacts
are under `.work/runs/stage2-1evx4h0v` with the following SHA-256 digests.

- `result.json` — `05e80b15aa6584a83b832cc084b13255af0ba2ae198f782708b4917862b8ff44`
- `inputs-before.json` and `inputs-after.json` — `8bde29c73d3b6ac5a06c422c8cecd367f2b589fa484a6849ae7730230bbceb2c`

An intermediate local run `stage2-03z4jdrp` passed for the `u8` extension
alone with 718 roots and 77 stage2 contracts. Neither local run recorded
or published a replacement for the earlier official report.

## Historical evidence

The 700 roots and 75 mappings described in the original recorder adapter
discussion in [specification.md](specification.md) refer to the earlier
word protocol specialization. The [trust boundary](trust-boundary.md)
continues to apply to the unchanged translation. The records below retain
their original scope.

### Accepted managed macOS run

> Evidence storage: the [committed summary](evidence/summary.json) describes the original accepted inputs. Full logs and repeated snapshots are in the [local archive](evidence/archive.json), not distributed in Git. Packaging has not rerun the full proof pipeline; current verification does not consume historical fixtures.

`stage2-nm6kf18d` passed on 2026-10-21 for `aarch64-apple-darwin` with CLI preparation patch
`c6f12abf3e1e3b6f2ec910179612f3a71d51351826f7b3c7bdb97e9df700e5eb`
and the current managed runtime identity checks. The immutable local
bundle is [accepted-managed.tar.gz — archived](evidence/archive.json) (`payload/aarch64-apple-darwin-2026-10-21-cli-integration/accepted-managed.tar.gz`),
with hashes in [MANIFEST.json — archived](evidence/archive.json) (`payload/aarch64-apple-darwin-2026-10-21-cli-integration/MANIFEST.json`).
Exact maintained input bytes, locks and frozen shared runner sources are preserved in
[accepted-inputs.tar.gz — archived](evidence/archive.json) (`payload/aarch64-apple-darwin-2026-10-21-cli-integration/accepted-inputs.tar.gz`);
retrieved release source/archive bytes are restored from source.lock.json.

The run passed native debug/release/original-source/doc suites, fresh extraction
against every maintained selected model, a local-package-only clean Lean rebuild,
and a transitive audit of **700 named roots** with **75 API mappings**.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted transitively.
Before/after fingerprints match and include actual Lean/Lake/native and extraction
Rust binary identities, verbose versions and native cfg. Native observations are
finite tests and remain separate from the quantified proofs.

Formal scope: 75 additional public mappings, for 96/171 supported built-in callable instances with default. Canonical checksum/update covers Table<0>/Table<1> under the exact recorded parameter, table-coherence and encoded-state preconditions. Sixteen-lane canonical message computation remains excluded.

All existing contracts and authored proofs are preserved. Fresh generated files
were copied directly from Aeneas output; their executable Lean matches the
historical models after excluding comments/whitespace. Preparation records raw
and relocated LLBC and checks exact whole-JSON equality except CRC file-name
metadata. Stage2 additionally retains the independently checked type-only GAT
lift, local-display alpha-renaming, standard bitreverse models and all five
negative normalization guards. These frontend/standard-model boundaries are
explicit trust assumptions, not compiler-correctness theorems.

The `x86_64-unknown-linux-gnu` files are candidate copies of native output. No fresh
Linux extraction, native test, Lean build or audit was performed. Historical Linux
success remains tied to the immutable historical evidence and all 88 baseline/228
stage2 input hash bindings. No login, commit, push, recording or publication was
performed by this migration.

The actual pinned CLI prerequisite checks passed for both profiles and stopped at
the expected uncommitted-source gate, before fetch, detached worktree creation or
recording. Logs and configuration identities are preserved inside the local archive
under the original `cli-prerequisites` member path. This does not claim a complete CLI recording.

The 700 audited roots comprise all 655 original roots plus 45 exact fixed-lane
word protocol wrappers. Structural checks compare every wrapper binder, result
and direct proof application against the preserved generic contract; the width
conditions, 75 API mappings and combined 96/171 coverage remain unchanged.

Earlier accepted input sets are preserved locally under this version’s
`.work/publication-backup/2026-10-22/`, with their original recorded inputs. They
are not distributed by a fresh clone; current archive descriptors describe only
their own inventoried payloads. The current configuration additionally fixes the nested preparation schema and
uses distinct lane-specialized declarations for recorder API mappings.

### Verification (2026-10-23)

Fresh macOS arm64 verification passed using the current source, configuration,
proof packages and regression inputs, without historical evidence inputs. This
run completed the configured native checks and oracles, fresh extraction/model
comparisons, standard Lake build, named theorem/axiom audits and unchanged
before/after fingerprints. It establishes only this profile's stated contracts.

Local-only result (relative to the historical version checkout; not distributed): `.work/runs/stage2-ruo3_ag1/result.json`, SHA-256 `bd12c3e111a62cc06959bdafa37d5ffb6cea05c05bf03189f9b0a877006c9c25`.
Input fingerprint: SHA-256 `164e5d2fdac8178f5d8a0d75c9c044d9f65eb7032762b1219219a92df9f69b31`. Linux was not run for this result.

### Verification (2026-10-29)

On `aarch64-apple-darwin` (macOS arm64), verification passed with the tracked, unchanged release source under `upstream/` and `cargo-proofs` 0.4.1 based on `344b4797d677636f57ba826dfc6afd22f4c90534` with the concrete API compatibility patch. Native debug, release, upstream and documentation tests passed separately from the formal checks. Fresh extraction and model equality, the Lean build, theorem and axiom audit (700 roots), and unchanged before/after input fingerprints passed. This source, layout and tool migration does not change the contracts or API scope.

The local-only run directory is `.work/runs/stage2-xw_uqhin`. Result SHA-256: `e7d4ab906c609dc1b9bfefcc3072e2ee885e6c1e2583defcd30968f4bc5537af`. Input fingerprint SHA-256: `021c864c2b0b14a80de3a9a441d668f71416f447dd3d52354b577cd87a4c3d58`.

In that 2026-10-29 verification, the CLI prerequisite API checks resolved all 75 mappings, but the source gate stopped the CLI before recording. CLI recording and publication were not performed in that verification.

### Official CLI recording

The official unpatched `cargo-proofs` CLI at `224bc1094792267e72dca5742bbcb714ec755ee6` (including merged PR #93) recorded 75 contracts from source revision `d0358890f8bdc8e72a376d225667ac162f89e3b8` as run `2981087e-e14c-442f-b9a6-b9b0139e90ae`. The standard Lean build, formal extraction and axiom audits passed. Rust-to-Lean translation was not rerun as part of this recording.
