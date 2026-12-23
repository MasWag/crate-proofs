# Verification results — adapted profile (add-only rewrite)

## Local replay on 2026-12-23

The isolated offline run `adapted-xfec_j0p` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 39 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
This audit covers adapted code and supporting lemmas. Formal equivalence to the release is outside this result. The restricted matcher theorem additionally requires a successfully parsed pattern with no star tokens, corresponding code points, case sensitivity and `pattern length + 4 ≤ usize::MAX`.
The local receipt is `.work/runs/adapted-xfec_j0p/result.json`
(SHA-256 `55427fc0dffb602af760c65c276df8f76c26b24694bbd6d2a1e20190bcb3c509`).

## Earlier evidence

The 2026-12-23 replay `adapted-pxqb_khq` audited 39 theorem roots, including
C3′. The previous status text and inventory restricted the literal flags unnecessarily.
Only the coverage notes and premise description changed. The contracts, proofs and
four release mappings are unchanged by this correction.

Earlier accepted local run: `.work/runs/adapted-gqck5h6l` (2026-12-15, round 3, aarch64-apple-darwin
macOS, `bash scripts/verify.sh --profile adapted --offline`), status `passed`. Earlier runs
(`adapted-ck4e7zre`, `adapted-om6vef8e`, `adapted-21o1m2pq`, `adapted-a9ek4vpn`) covered the
same or smaller theorem sets.

- Inputs: release `.work/source` plus `patches/cargo-workspace.patch` and
  `patches/adapted-module.patch`, derived into `.work/adapted` and checked file by file
  against [adapted-source.json](adapted-source.json) before and after the run. Same tool lock
  as the default profile. Input fingerprints identical before and after.
- Extraction: `scripts/check-extraction.py adapted` regenerated `GlobAdapted.lean` byte for
  byte (no axioms/opaque/sorry).
- Lean: clean `lake build`; audit of 39 theorems (7 mapped API theorems, 4 further public
  API theorems incl. `matches_with_restricted_api`, 2 checked refutations, 26 helper/spec
  theorems); only `propext`, `Classical.choice`, `Quot.sound`.
- Mapped (adapted, not release-API) claims: `Pattern::new` and `FromStr::from_str` against
  the spec (C1 errors and acceptance: `new_spec_api`, `from_str_spec_api`); `Pattern::escape`
  (C2, `escape_api`); `Pattern::matches_with` / `matches` (total; equal to the
  release-algorithm model `mfM`: `matches_with_api`, `matches_api`); `MatchOptions`
  `Ord::cmp` / `PartialOrd::partial_cmp` (C5).
- Further audited results: `matches_with_restricted_api` (matcher = `GlobSpec.Matches` for
  wildcard-free spec tokens and `case_sensitive = true`), `glob_001_refutation`,
  `glob_002_refutation` (checked disagreement of the adapted bodies with the spec),
  `escape_roundtrip_api` (C3′ on the adapted bodies for every case-sensitive
  option value, given matching code points and `3 × length + 4 ≤ usize::MAX`), `escape_guarantee_doc` (C3 on the spec),
  `escape_guarantee_cs`, `pmodel_spec`, `matches_refine`.
- Native (separate evidence) in `.work/adapted`: 26 unit tests = 17 release tests + 6
  differential tests (release vs adapted; `escape` on inputs ≤4 chars plus 50,000 random)
  + 3 finding reproducers (GLOB-001..003); 1 integration test; 7 doctests (5 passed, 2
  ignored).

Open: C1 `Denotes` for patterns with `*`/`**` (needs soundness of the release's
`EntirePatternDoesntMatch` pruning and of `**` collapsing) and for case-insensitive matching
(refuted by GLOB-001/002 in Lean on the adapted bodies and natively on the release),
`Pattern::as_str` and the `Pattern` derives (blocked in Aeneas and in the Creusot probe,
see [../../../creusot/README.md](../../../creusot/README.md)). See
[api-inventory.md](api-inventory.md).
