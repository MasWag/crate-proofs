# Verification results — adapted profile

## Full managed replay on 2026-12-23

The isolated offline run `adapted-vl_qu3at` passed on `aarch64-apple-darwin`.
The expanded audit checked 49 theorem roots and their transitive axioms.
Extraction and input stability checks passed. The earlier successful
`adapted-fq0mesoe` replay covered 46 roots before the new inventory.

**D4 is proved for the adapted parser.** Given valid UTF-8, no whitespace
inside a number, `SimpleSpans` and a successful documented parse of value
`v`, `parse_duration_complete_simple` returns a successful duration with
`v / NS` seconds and `v % NS` nanoseconds. It combines `obs_complete_simple`
with the checked parser refinement and the result representation lemmas.
The `ne_offset_doc` theorem constrains the documented model's error offset.
The release discrepancy in HUMANTIME-007 remains.

The frozen specification and parser model are unchanged. Of 20 original
obligations, 18 are restated and proved. The original `obs_panic_doc` is
refuted and its amendment is proved. `format_duration_roundtrip` remains open.
Native comparisons passed separately. They do not prove equivalence between
the release and its add-only rewrite.

## Scoped check on 2026-12-23

The isolated managed replay `adapted-vq88_0re` reported proof errors in
`Proofs/DurationSound.lean`. The revised proofs expose the fractional arithmetic branches,
bound the accumulated nanoseconds directly and split the scanner cases individually.
The theorem statements and parser model are unchanged.

From the staged Lean package, `lake env lean -j1 -M4800 Proofs/DurationSound.lean`
exited successfully with warnings. The checked file's SHA-256 is
`de414abdd23342a69d1c5b3f568c0bbef98bc393595eef216636ff83843e99a8`.
This check covers that module alone. The subsequent full replay above supersedes this module check.

## Historical managed evidence

Accepted local managed run: `adapted-h4ohxxnr` (2026-12-15, aarch64-apple-darwin, macOS;
result.json SHA-256 `52ed4a62…`), status **passed**. The run derived `.work/adapted` from the
locked release plus the recorded add-only patches, ran the native differential test (debug
and release), checked the specification derivation, regenerated
`Generated/aarch64-apple-darwin/HumantimeAdapted.lean` byte for byte, cleaned and rebuilt
the Lean package, audited the 46 theorems of [theorems.json](theorems.json) and their axioms
(only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `native_decide` or added
axiom), and found identical input fingerprints before and after. Earlier runs: `adapted-ymhw5o5k` passed with the first 30 theorems; `adapted-arpbkfw7`
failed only because files outside the proof tree were edited during it.

**Scope.** Every theorem here is about an adapted function (an add-only byte-slice rewrite of
a release body), not about the release API; none is a proofs.rs claim. Correspondence rests on
review and the differential test (1,112,064 scalar values for the whitespace table and UTF-8
decoder, 2,400,752 duration strings, 196,205 timestamps, 29,329,240 formatter calls covering
every day 1970–9999 at all five precisions; all agree in debug and release, including panics).
Trusted models: `duration_new_adapted` for `Duration::new` (carry and overflow panic),
`SystemTime` as its duration since the epoch, `ValidUtf8` (the `&str` invariant) for the
duration parser, and Aeneas's models of slices, `Vec`/`to_vec` and integers.

The specification was written by a separate agent before the proofs and frozen; its files
still match the hashes recorded at freeze: `specification.md` `be341df2…`,
`spec-draft/SpecModel.lean` `9ec82a5c…`, `spec-draft/NOTES.md` `4b6f9534…`. NOTES.md says no
finding had been reported upstream; that was written without an upstream search — see
[../../../verification/findings/README.md](../../../verification/findings/README.md) for the
actual upstream status.

## RFC 3339 formatter (core calendar algorithm)

| Theorem | Statement |
| --- | --- |
| `format_ok` (F1) | `secs < 253402300800`, `nanos < 10^9`, `prec ≤ 4` ⇒ returns `some (buf, off)`, `off < 30`, `buf[..=off] = render secs nanos prec` |
| `format_none` (F2) | `secs ≥ 253402300800` ⇒ returns `none` (release `fmt::Error`) |

`render` uses the specification's summation calendar and `civilOfSecs`; the proof shows the
release's 400/100/4/1-year decomposition and month walk yield a `CivilOf` witness over the whole
range (`CivilMath.cycles`, `code_civil`, `month_loop_spec`), identified with `civilOfSecs` by
`civilOf_unique` and `civilOfSecs_spec`. Spec obligations proved: `civilOf_unique`,
`civilOfSecs_spec`, `civilOfSecs_year_lt`, `daysBeforeYear_closed`, `render_spec`,
`render_length`.

## Timestamp parsing

| Theorem | Statement |
| --- | --- |
| `parse_weak_obs`, `parse_strict_obs` (T4) | for every byte slice, the result equals the observed-behaviour model `parseWeakObs` / `parseStrictObs` (values and exact errors) |
| `weak_out_of_range`, `strict_out_of_range` (T2) | well-shaped input with fields outside `FieldsOK` ⇒ `Err(OutOfRange)` |
| `timestamp_from_str_eq`, `timestamp_from_str_obs` (T5) | `Timestamp::from_str` rewrite = weak parser |
| `parse_weak_complete`, `parse_strict_complete` (T1) | every canonical RFC 3339 UTC timestamp (`tsText` with `FieldsOK`, `FracOK`, accepted separator/offset) parses to `tsValue` |
| `refute_strict_trailing_z`, `refute_strict_empty_fraction`, `refute_strict_bad_offset`, `refute_strict_lowercase`, `refute_strict_minus_zero`, `refute_weak_offset_ignored`, `refute_weak_trailing_z` | T3 (documented contract) refuted on the NOTES witnesses (HUMANTIME-002/003/004/010) |

The value part of T4 includes `daysFromCivil` (via `civil_days_spec`, which relates the
release's closed leap-year formula to the summation model) and nanoseconds from the first nine
fraction digits. Timestamp model obligations proved: `parseWeakDoc_ok_iff`, `parseStrictDoc_ok_iff`,
`parseStrictDoc_ok_weak`, `parseWeakDoc_value_lt`, `weak_doc_canonical_obs`, `weak_err_agree`,
`parse_render` (round trip of the documented strict parser with `render`).

## Duration parsing

| Theorem | Statement |
| --- | --- |
| `parse_duration_out`, `parse_duration_obs_some`, `parse_duration_obs_none` (D5) | for valid UTF-8 input, returns `ok r` with `RelD r v` exactly when `durationObs = some v`, and panics exactly when `durationObs = none` |
| `duration_from_str_eq` (D6) | `Duration::from_str` rewrite = `parse_duration_adapted` |
| `parse_duration_sound` (D3) | valid UTF-8, `¬ WsInNumber`: every `Ok` is the exact documented value; every non-overflow error is the documented error (release `NumberExpected` offset convention, `docModeNE`); a panic happens only where the documented result is `NumberOverflow` |
| `obs_panic_doc_refuted`, `parse_duration_panics_ws` | frozen obligation `obs_panic_doc` false as written (spec amendment A1, [spec-amendments.md](spec-amendments.md)) |
| `d2_refuted_H1`, `d2_false` (D2 refuted) | `"18446744073709551615s 1000ms"` panics (HUMANTIME-001) |
| `d1_refuted_H1`, `d1_refuted_H2` (D1 refuted) | documented result differs on H1 (panic vs `NumberOverflow`) and on `"1 2s"` (12 s vs `UnknownUnit`, HUMANTIME-005) |

`RelD (Ok d) v` means `v = ok (secs·10^9 + nanos)` with `nanos < 10^9`; errors map field by
field. Duration model obligations proved: `obs_ok_sound`, `obs_err_sound`, `doc_total`, and the
amended `obs_panic_doc_ws`. **Unproved:** D4 (completeness on `SimpleSpans` input; needs
`obs_complete_simple`). D1 refutations for H3–H8 are native-only (HUMANTIME-006/-007).

### Historical specification obligations

16 of 20 proved; the remaining four are recorded in `theorems.json`: `obs_panic_doc`
(refuted as written, amended as A1 and proved in amended form) and the open
`obs_complete_simple`, `ne_offset_doc`, `format_duration_roundtrip` (checked by
`scripts/spec-split.py --check` against `theorems.json`).

Tools: as in the default profile (Aeneas `be86ab0f…`, Charon `08d7c9d5…`, unpatched; Lean
4.35.0; extraction Rust `nightly-2026-09-17`; native Rust 1.94.1; tool store `1637c2ad…`).
