# glob 0.3.4 public API coverage ledger

Method → tool → status, after the accepted runs recorded in [results.md](results.md) and
[../default/results.md](../default/results.md). Contract numbers (Cn) and choices (Un)
refer to [specification.md](specification.md). The Creusot probe is recorded in
[../../../creusot/README.md](../../../creusot/README.md) (blocked; no Creusot claims).

Status values: **proved (release)** = theorem on the unchanged release body;
**proved (adapted)** = theorem on the disclosed add-only `u32` rewrite (correspondence to
the release by review and native differential tests, not proof); **refined (adapted)** =
proved total and equal to a code-point transcription of the release algorithm, but not
related to the independent spec; **refuted (native)**; **unproved (blocked)**;
**excluded** with reason.

| Method | Tool | Status | Theorem / evidence |
| --- | --- | --- | --- |
| `Pattern::new` | Aeneas (adapted) | proved (adapted): C1 errors and acceptance — `Err` iff `GlobSpec.parse` fails, same `pos` and message kind; `Ok` tokens = the release's token compilation (`compileFrom`, a transcription of the release tokenizer) of the spec tokens | `GlobProofs.new_spec_api` (premise `cps chars = cpOf p`, `len + 4 ≤ usize::MAX`); `pmodel_spec`, `new_spec` |
| `<Pattern as FromStr>::from_str` | Aeneas (adapted) | proved (adapted): C1 errors/acceptance | `GlobProofs.from_str_spec_api` |
| `PatternError` `pos` / `msg` (as produced by `new`) | Aeneas (adapted) | proved (adapted) via `new_spec_api` (`msg` as `ErrorKindAdapted`) | `new_spec_api` |
| `Pattern::matches_with` | Aeneas (adapted) | refined (adapted): total; `true` iff the release-algorithm model `mfM` returns `Match`. **Proved against `GlobSpec.Matches` (adapted) for a restricted class**: spec tokens without `*`, `**/` or trailing `**`, and `case_sensitive = true` (any literal flags) — `matches_with_restricted_api`. **Refuted in general** — on the adapted bodies by checked Lean theorems and on the release natively: GLOB-001 (`glob_001_refutation`, case-insensitive range `[0-Z]` vs `a`) and GLOB-002 (`glob_002_refutation`, trailing `**/` vs `abc`). Open: patterns with `*`/`**` (requires a soundness proof of the release's `EntirePatternDoesntMatch` pruning and of `**` collapsing) and case-insensitive matching outside the refuted cases | `matches_with_api`, `matches_refine`, `matches_with_restricted_api`, `glob_00{1,2}_refutation` |
| `Pattern::matches` | Aeneas (adapted) | refined (adapted) as `matches_with` at `MatchOptions::new()`; restricted spec agreement follows by combining `matches_api` with `matches_with_restricted_api` at `MatchOptions::new()` (no single theorem); refuted (checked + native) by GLOB-002 | `GlobProofs.matches_api` |
| `Pattern::escape` | Aeneas (adapted) | proved (adapted): C2 exact output (premise `3·len < usize::MAX`); C3 round trip proved on the spec (`escape_guarantee_doc`, and for every case-sensitive option value) and on the adapted bodies (`escape_roundtrip_api`: escape → new → `matches_with` accepts exactly the input; `matches` is `matches_with` at `MatchOptions::new()` by `matches_api`; round-trip premise `3·len + 4 ≤ usize::MAX`). C3′ covers every case-sensitive option value, including both literal flags, on the spec and adapted bodies | `escape_api`, `escape_roundtrip_api`, `escape_guarantee_doc`, `escape_guarantee_cs` |
| `MatchOptions::new` | Aeneas (release) | proved (release): C4 | `GlobDefaultProofs.match_options_new` |
| `MatchOptions: Default::default` | Aeneas (release) | proved (release): C4 | `GlobDefaultProofs.match_options_default` |
| `MatchOptions: Clone::clone` / `Copy` | Aeneas (release) | proved (release): C5 | `GlobDefaultProofs.match_options_clone` |
| `MatchOptions: PartialEq::eq` / `Eq` | Aeneas (release) | proved (release): C5 | `GlobDefaultProofs.match_options_eq` |
| `MatchOptions: Ord::cmp` | Aeneas (adapted) | proved (adapted): C5 | `GlobProofs.match_options_cmp_api` (release derive calls `Ord for bool`, which has no model in the pinned Aeneas library; extraction emits an axiom) |
| `MatchOptions: PartialOrd::partial_cmp` | Aeneas (adapted) | proved (adapted): C5 | `GlobProofs.match_options_partial_cmp_api` |
| `Pattern::as_str` | Aeneas, Creusot (probe) | unproved (blocked) | Aeneas: `String` is opaque (deref is an axiom). Creusot: release requires annotation adaptation; `as_str`'s meaning depends on `new`, whose release body needs unspecified `str::chars`. |
| `Pattern: Clone`, `PartialEq`/`Eq`, `PartialOrd`/`Ord`, `Default` (derived) | Aeneas, Creusot (probe) | unproved (blocked) | Aeneas: `String` fields opaque; `Vec`/slice comparison unmodelled. Creusot 0.14: `DeepModel` on `Pattern` rejected (private fields), derived `Ord` needs `OrdLogic` on deep models. |
| `<PatternError as Error>::description` | — | excluded (Formatter) | Extraction pulls `Display`/`Debug` supertrait instances, emitted as axioms. |
| `glob`, `glob_with` | — | excluded (filesystem IO) | GLOB-003 reproduces their pattern pre-validation natively. |
| `Paths: Iterator::next` | — | excluded (filesystem IO) | |
| `GlobError::path`, `error`, `into_error`, `From<GlobError> for io::Error`, `Error for GlobError` | — | excluded (Path / io::Error / dyn Error) | |
| `Pattern::matches_path`, `matches_path_with` | — | excluded (Path/OsStr) | |
| `Display`/`Debug` impls | — | excluded (Formatter) | |
| `Hash` derives | — | excluded (Hash) | |
| `GlobResult`, struct declarations, auto traits | — | no behaviour | |

Core algorithms: the parser is proved against the independent grammar and error rules
(adapted body). The matcher is proved equal to a transcription of the release algorithm
(adapted body) and against the independent semantics for wildcard-free patterns under
case-sensitive options; GLOB-001/002 are refuted on the adapted bodies (checked Lean) and on
the release (native), and wildcard patterns / case-insensitive matching remain open.
