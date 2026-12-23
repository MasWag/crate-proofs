# Specification amendments (adapted profile)

The frozen draft (`spec-draft/SpecModel.lean`, `specification.md`) is not edited. Amendments
are recorded here with their reason and the evidence that triggered them.

## A1 — `obs_panic_doc` needs the `¬ WsInNumber` premise (2026-12-15)

- Trigger: the proof agent proved the obligation false as written
  (`HumantimeProofs.obs_panic_doc_refuted`, witness `"1 8446744073709551615s 1000ms"`:
  `durationObs = none`, `durationDoc = some (err (unknownUnit 2 2 [] 1))`, `WsInNumber` holds).
- Reason (from the specification agent): `obs_panic_doc` is meant to say "the release panics
  only where the documented result is `NumberOverflow`", and it is only well defined under the
  same scope as the other §4.1 relations (`obs_ok_sound`, `obs_err_sound`,
  `obs_complete_simple`) and contract D3: inputs with no whitespace inside a number. Under R1
  the release merges `1 8446744073709551615` into one literal, so the release and the
  documented model parse different spans; a panic there need not match a documented
  `NumberOverflow`. Leaving out the premise was a drafting omission, not a deliberate
  stronger claim; the corpus check missed it because no generated input combined R1 with the
  exact 2^64 s boundary.
- Amended statement (proved as `HumantimeProofs.obs_panic_doc_ws` when closed):
  `ValidUtf8 s → ¬ WsInNumber s → durationObs s = none → durationDoc s = some (.err .numberOverflow)`.
- Unaffected: contracts D1–D5 (D3's panic clause already has the premise) and the H1 witness
  (no whitespace inside a number).
