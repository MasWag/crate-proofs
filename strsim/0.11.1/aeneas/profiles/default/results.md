# strsim 0.11.1 verification results

The default profile passed on `aarch64-apple-darwin`. It regenerated and
byte-compared three Lean models, cleaned the local Lake package, rebuilt
the proof modules, and audited three theorems. The input fingerprints
before and after the run match.

| Rust input | Audited theorem and guarantee |
| --- | --- |
| Unchanged release `generic_hamming` | [`StrsimProofs.generic_hamming_spec`](proofs/Proofs/Hamming.lean) proves successful return of the mismatch count for equal-length traversals and `DifferentLengthArgs` otherwise. It assumes successful iterator conversion, a finite trace for each iterator, successful `PartialEq::ne` for every element pair according to the supplied comparison, and a representable paired-prefix mismatch count. |
| [Levenshtein scalar-slice adaptation](../../../verification/adaptations/levenshtein.md) | [`StrsimProof.levenshtein_scalars_correct`](proofs/Proofs/Levenshtein.lean) proves successful return of the independent prefix recurrence when the sum of the scalar counts fits in `usize`. |
| [OSA scalar-slice adaptation](../../../verification/adaptations/osa.md) | [`StrsimOsaProof.osa_distance_scalars_correct`](proofs/Proofs/Osa.lean) proves successful return of the independent restricted-transposition recurrence when the sum of the scalar counts and the right count plus one fit in `usize`. |

Each theorem's transitive axiom set is `propext`, `Classical.choice`, and
`Quot.sound`. The proofs rely on the Rust-to-Lean translation and the
pinned standard-library models, including the vector allocation model.
The checked recurrences cover the two adapted bodies. Release equivalence,
UTF-8 traversal, and real allocation behavior remain outside those theorems.
The [release extraction ledger](../../../verification/release-extraction.md)
explains the remaining 13 public algorithms and their tool or model
boundaries. The formatting and error traits are outside this profile.

## Selected inputs and evidence

- The [registry archive and file inventory](../../../source.lock.json)
  identify the unchanged 0.11.1 release. The extraction scopes and exact
  required generated definitions are in the [profile configuration](verification.json).
- The [tool lock](toolchain.lock.json) pins unmodified Aeneas
  `b434e6e83413c88a359dd15a2068885ccc4744c2` and its compatible unmodified
  Charon `d8d7ce8db0d39b017f79d139ecf838134e22c14e`. The profile uses
  extraction Rust `nightly-2026-11-25`, native Rust `1.94.1`, and Lean
  `v4.36.0`. Charon used the pinned Rust sysroot after Miri's sysroot setup
  failed in this environment. The managed setup runs Charon's locked Cargo
  build from a neutral directory to avoid the repository's unused inherited
  Cargo patch changing the upstream lockfile.
- The local accepted run is
  [`default-vy4n8g_y`](../../../.work/runs/default-vy4n8g_y/result.json).
  Its result SHA-256 is
  `e5c966ce74286c4594d64ca0dd35091131ae01487801c7123292522a58062edf`.
  The matching input fingerprint SHA-256 is
  `dc49dcf3a01ccc4453208d86b3421fe6cea0b9a28fb586fe1161c4b77b21a34e`.
  The [auditor result](../../../.work/runs/default-vy4n8g_y/audit/result.json)
  has SHA-256
  `fc2905880f37336f869da27bc81c345d19617f71119f6898be02a29d94c5e05a`.
  Local run files are under ignored `.work/`. Run `bash scripts/verify.sh
  --offline` from the version directory after setup to regenerate them.
- The [acceptance summary](evidence/summary.json) and [archive descriptor](evidence/archive.json)
  identify the original run records. The verified archive is stored locally in
  `.work/evidence-archives/`.

## Native evidence

The same run passed 88 release unit tests, eight integration tests, and
11 doctests. It also passed the Levenshtein adaptation comparison over
609,961 ordered Unicode input pairs and the OSA comparison over 24,336
pairs plus its unrestricted-transposition control. These finite controls
support the source correspondence arguments. The separate [native findings
and differential probes](../../../verification/findings/README.md) document
the observed Sørensen–Dice bug, README mismatch, and generic traversal
boundary.
