# glob 0.3.4 — independent contracts (adapted profile)

The specification agent wrote this document on 2026-12-14 from the public documentation of
the checksum-pinned release in `.work/source` (rustdoc of `src/lib.rs`, `README.md`), the
crate's own tests, and POSIX `fnmatch` conventions where the documentation defers to "Unix
shell style". It was written before any generated Lean model was read and does not follow the
private helper structure of the release (`matches_from`, `MatchResult`, token collapsing,
`has_metachars`, `is_recursive`).

- Formal model: [spec-draft/GlobSpec.lean](spec-draft/GlobSpec.lean). It uses only Lean core
  and compiles with `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0 lean GlobSpec.lean`, with no
  `sorry` and no axioms. Every `#guard` holds.
- Undocumented choices and candidate findings: [spec-draft/NOTES.md](spec-draft/NOTES.md).
- Inventory of public items: [../../../api-inventory-draft.md](../../../api-inventory-draft.md).

Each documented statement below is labelled **[doc]**. A statement taken from a release test
is labelled **[test]**. A choice made where the documentation is silent is labelled
**[choice Un]**. If the release disagrees with a choice, the prover reports a finding and
does not change the contract.

## 1. Scope and target

- Target `aarch64-apple-darwin` (Unix), with default features (the crate has none).
  `std::path::is_separator(c)` holds exactly when `c = '/'`, and `cfg!(windows)` is false.
  The backslash `\` is an ordinary character.
- In scope are the pure string-level functions: `Pattern::new`, `FromStr for Pattern`,
  `Pattern::escape`, `Pattern::matches`, `Pattern::matches_with`, `Pattern::as_str`, the
  derived `Clone`/`PartialEq`/`Ord`/`Default` on `Pattern`, `MatchOptions::new`, the derived
  `Default`/`Clone`/`Copy`/`PartialEq`/`Ord` on `MatchOptions`, the public fields of
  `PatternError`, and `<PatternError as Error>::description`.
- Out of scope are filesystem walking (`glob`, `glob_with`, `Paths`, `GlobError`,
  `GlobResult`), `Path` arguments (`matches_path`, `matches_path_with`), `Display`/`Debug`,
  `Hash`, and `dyn Error` accessors. The inventory gives a reason for each.

## 2. Conventions and trusted boundaries

- A Rust `&str` or `String` is the list of its Unicode scalar values, `s.chars()`, written
  `List Char`. Decoding UTF-8 into chars and encoding chars into a `String` is a trusted std
  boundary. Positions are character indices, as the `pos` field documentation says
  ("character index") **[doc]**.
- `original: String` stores a copy of the pattern. `String` storage and `to_string()` are
  trusted to preserve the char sequence.
- Every Rust `&str` satisfies `ValidStr s := utf8Len s ≤ isize::MAX`. This is a language
  invariant, not an extra premise.
- The model does not cover heap allocation failure. That includes capacity overflow when an
  element count times the element size exceeds `isize::MAX`, and stack exhaustion from deep
  recursion. Section 12 states the only explicit premise, for `escape`.
- Theorem shape. For each function `f` in scope the prover proves
  `∀ x, premise x → ∃ out, f x = ok out ∧ Post x (abs out)`. Here `abs` maps a Rust value
  to its spec view: `usize` to `Nat` (`.val`), `&str`/`String` to `List Char`,
  `PatternError { pos, msg }` to `(pos, msg)`, and a `Pattern` `pat` to the `PatternView`
  `⟨as_str pat, λ s o. matches_with pat s o, λ s. matches pat s⟩`. A Rust `Err` is an `ok`
  outcome that carries the error value. A panic or a failed machine operation is never an
  acceptable outcome.

## 3. Pattern syntax

These are the documented rules **[doc]**:

| Text | Meaning |
| --- | --- |
| `?` | any single character |
| `*` | any (possibly empty) sequence of characters |
| `**` | the current directory and arbitrary subdirectories. It must form a single path component, so `**a` and `b**` are invalid, and a run of more than two `*` is invalid. |
| `[...]` | any character in the set. `x-y` is the range from `x` to `y` in Unicode order, inclusive. An unclosed bracket is invalid. |
| `[!...]` | any character not in the set |
| `]` right after `[` or `[!` | a member of the set, not its end: `[]]` and `[!]]` |
| `-` at the start or end of a set | a literal member: `[abc-]`, `[-abc]` |
| `[?]`, `[*]`, `[[]`, `[]]` | match the metacharacter itself |
| anything else | a literal character |

The precise grammar implemented by `parse` (`GlobSpec.parseFrom`) reads the pattern from
left to right:

- Star runs. Let `k` be the index of the first `*` of a maximal run. A run of one `*` is the
  token `star`. A run of three or more is an error. A run of exactly two is a recursive
  wildcard. It must stand at a component start: `k = 0`, or the pattern character at
  `k − 1` is `/`. It must also be followed by the end of the pattern or by `/`:
  - `**` at the end of the pattern is the token `recAll`.
  - `**/` is the token `recDir`, and the `/` belongs to the token **[choice U4]**.
- Bracket expressions. After `[`, an optional `!` marks negation, but only if at least one
  more character follows it. Then one character is taken unconditionally as the first member,
  which may be `]`. The body runs up to the next `]`. If there is no such `]`, the bracket is
  invalid. So `[]`, `[!]`, `[!` and `[` are all invalid.
- Set members (`setItems`) are read from left to right. A character followed by `-` and one
  more character forms a range. Every other character is a single member **[choice U3]**.
  This gives the documented cases: `[a-c-]` is `a-c` plus `-`, and `[-a]` is `-` plus `a`.
  It also fixes the undocumented ones: `[a-c-e]` is `a-c`, `-`, `e`; `[]-a]` is the range
  `]`–`a`; `[--0]` is the range `-`–`0`.
- A range whose start is greater than its end is accepted and is empty **[test]**: `[2-1]`
  matches neither `1` nor `2`.
- Every other character is `lit c`. That includes a lone `]`, `!`, `-`, `/`, `.` and `\`
  **[choice U7]**.

## 4. `Pattern::new(p)` — contract C1 (`NewPost`)

For every `p` (with `ValidStr p`), `Pattern::new(p)` returns without panicking.

- It returns `Ok(pat)` exactly when `parse p = ok toks`. Then `as_str(pat) = p`, and `pat`
  denotes `toks` under every option value (§7, `Denotes`).
- It returns `Err(PatternError { pos, msg })` exactly when `parse p = error (pos, k)`. Then
  `msg = k.msg`, which is one of the release constants:

| Kind | `msg` (exact) |
| --- | --- |
| `wildcards` | ``wildcards are either regular `*` or recursive `**` `` |
| `recursiveWildcards` | `recursive wildcards must form a single path component` |
| `invalidRange` | `invalid range pattern` |

The kinds are assigned as follows. A run of three or more `*` is `wildcards`. A `**` that is
not a whole component is `recursiveWildcards`. An unclosed bracket is `invalidRange`. The
pairing of message and condition comes from the constant names and the release tests.

The error position is documented only as "approximate" **[doc]**. The spec fixes it exactly.
The leftmost offending construct reports the error, where `k` is the index of the first `*`
of the run or of the `[`:

| Condition | `pos` | Evidence |
| --- | --- | --- |
| run of three or more `*` | `k + 2` | `a/*****` gives 4 **[test]** |
| `**` not at a component start | `k − 1` (the preceding character) | `a**b` gives 0, `a/bc**` gives 3, `a/b**c**d` gives 2 **[test]** |
| `**` at a component start, followed by a character other than `/` | `k + 2` (that character) | `a/**b` gives 4, also through `FromStr` **[test]** |
| unclosed `[` or `[!` | `k` | `abc[def`, `abc[!def`, `abc[`, `abc[!`, `abc[d`, `abc[!d`, `abc[]` and `abc[!]` all give 3 **[test]** |

The rows apply in this order. The length check comes before the component check, and the
check of the preceding character comes before the check of the following one (`a**b` gives
0). The rule for positions on inputs that no test covers is **[choice U1]**.

## 5. Observables of a `Pattern`

- `as_str(&self) -> &str` returns the original pattern (C1) **[doc]**.
- `Default`: `Pattern::default()` has the view of `Pattern::new("")`. Its `as_str` is `""`
  and it matches only the empty string, under every option value. Contract C7
  (`PatternDefaultPost`), **[choice U11]**.
- `Clone`: the clone has the same `as_str` and the same matching behaviour. Contract C8
  (`PatternClonePost`).
- Derived `PartialEq`/`Eq`, `PartialOrd`/`Ord`: on patterns built by
  `new`/`from_str`/`default`/`clone`, `a == b` iff `a.as_str() == b.as_str()`, and
  `a.cmp(b)` is the lexicographic order of `as_str` by scalar value. For valid UTF-8 that is
  the same as `str` byte order. `partial_cmp` is `Some(cmp)`, and `lt`/`le`/`gt`/`ge`/`max`/
  `min`/`clamp` follow from it. Contract C6 (`PatternEqPost`, `PatternCmpPost`),
  **[choice U6]**. The fields are private, so this is the only observable reading.

## 6. Matching semantics

`Matches o ps toks s` (an inductive relation in the Lean file) is the declarative meaning of
a token list. The top level is `Matches o true toks s`. The flag `ps` holds when the
character before the unread input is `/`, or when there is no such character. It holds at
the start of the string.

The rules, for an input character `d`:

- `lit c` matches `d` iff `charEq o c d`, that is, `c` is `d` or one of its case variants.
  Case variants exist only when `case_sensitive` is false. They are the ASCII upper and lower
  forms of `d`; the field doc says "only considers upper/lower case relationships between
  ASCII characters" **[doc]**. A literal `/` matches only `/`, and a literal `.` matches a
  leading `.` under every option value.
- Wildcard admissibility, `wildOk o ps d` **[doc]**:
  - Under `require_literal_separator`, `d ≠ '/'`. "Path-component separator characters ...
    must be matched by a literal `/`, rather than by `*` or `?` or `[...]`."
  - Under `require_literal_leading_dot`, `¬(ps ∧ d = '.')`. A `.` that starts the string or
    follows a `/` "requires that `.` appears literally in the pattern; `*`, `?`, `**`, or
    `[...]` will not match".
  - `[!...]` counts as a `[...]` for both rules **[choice U8]**. `[/]` does not match `/`
    under `require_literal_separator`, and `[.]` does not match a leading `.` under
    `require_literal_leading_dot` **[test]**.
- `any` (`?`) matches one `d` with `wildOk`.
- `within items` matches one `d` with `wildOk` and `inSet o items d`. `inSet` holds when
  some case variant of `d` is a single member or lies in a range `lo ≤ · ≤ hi`. With
  case-insensitivity the set is closed under ASCII case equivalence, whatever the endpoints.
  A reversed range stays empty **[choice U2]**.
- `except items` matches one `d` with `wildOk` and `¬ inSet o items d`. With
  case-insensitivity, `[!a]` matches neither `a` nor `A` **[test]**.
- `star` matches any `w`, including the empty string, whose characters each satisfy
  `wildOk` in their own context (`wildRun`). Without `require_literal_separator`, `*`
  crosses `/` **[test]**, and it is still subject to the leading-dot rule after each `/`
  it consumes.
- `recDir` (`**/`) matches `w` when `w` is empty or ends with `/`. That is a whole run of
  complete path components, possibly none and possibly with empty components, each followed
  by its separator. No component of `w` may start with `.` under
  `require_literal_leading_dot`.
- `recAll` (`**` at the end of the pattern) matches any remainder `w`: the current directory
  and any subdirectories. The same leading-dot restriction applies.
- `require_literal_separator` does not restrict `recDir` or `recAll`. The documentation lists
  only `*`, `?` and `[...]`, and `glob_with` forces that flag on while relying on `**`
  **[choice U5]**.
- Consecutive recursive components such as `a/**/**/b` need no special rule: `recDir recDir`
  denotes the same strings as `recDir` **[test]**.
- A literal `/` before `**` is an ordinary literal. `a/**` matches `a/` and `a/x/y`, but not
  `a`. A literal `/` after `**` must also be matched, so `a/**/` matches `a/` and `a/b/`,
  but not `a/b` **[choice U4]**.

`GlobSpec.matchesB` is an exhaustive, non-pruning decision procedure that enumerates every
split. The theorem `matchesB_iff` proves it equivalent to `Matches`, and it is used only for
the `#guard` sanity checks. The checks cover the three rustdoc examples, every pattern-level
assertion of the release unit tests, and one probe for each undocumented choice.

## 7. `matches_with` and `matches` — part of contract C1 (`Denotes`)

For `pat = Pattern::new(p)?` with `parse p = ok toks`, every `s` and every `o`:

- `pat.matches_with(s, o)` returns, without panicking, a `b` with
  `b = true ↔ Matches o true toks s` **[doc]**.
- `pat.matches(s) = pat.matches_with(s, MatchOptions::new())` **[doc]**.

The same holds for `Pattern::default()`, with `toks = []` (C7).

## 8. `Pattern::escape(s)` — contracts C2, C3

- C2 (`EscapePost`), exact output: each of `?`, `*`, `[`, `]` becomes `[c]`, and every
  other character, `!` included, is copied in order. The test pins
  `"_[_]_?_*_!_"` ↦ `"_[[]_[]]_[?]_[*]_!_"` **[test]**. Premise: `EscapePremise s`
  (§12).
- C3 (`EscapeGuaranteeDoc`), the documented guarantee: "The resulting string will, when
  compiled into a `Pattern`, match the input string and nothing else" **[doc]**. The phrase
  "match" refers to `Pattern::matches`, which uses `MatchOptions::new()`. Formally:
  `∀ s, ∃ toks, parse (escape s) = ok toks ∧ ∀ t, Matches new true toks t ↔ t = s`. This is
  an obligation on the spec alone. Together with C1 it gives `EscapeGuaranteeImpl`:
  `Pattern::new(&Pattern::escape(s))` is `Ok(pat)` and `pat.matches(t) ↔ t = s`.
- C3′ (`EscapeGuaranteeCaseSensitive`) is derived and not documented: the same holds for
  every option value with `case_sensitive = true`. It cannot hold with
  `case_sensitive = false` when `s` contains an ASCII letter (`escape "a"` matches `"A"`).
  That is intended, not a finding.

## 9. `FromStr for Pattern` — C1

`"p".parse::<Pattern>()` (`from_str`) satisfies `NewPost p`, so it behaves exactly like
`Pattern::new` **[doc by signature; test `test_pattern_from_str`]**.

## 10. `MatchOptions` — contracts C4, C5

- Public fields `case_sensitive`, `require_literal_separator`, `require_literal_leading_dot`
  hold plain `bool` values.
- `MatchOptions::new()` is `{ true, false, false }` **[doc]** (`OptionsNewPost`).
- `MatchOptions::default()` is `{ false, false, false }` **[doc: the note on `new`, plus the
  derive]** (`OptionsDefaultPost`).
- Derived `PartialEq`/`Eq`: equality of all three fields (`OptionsEqPost`).
- Derived `PartialOrd`/`Ord`: lexicographic in declaration order, with `false < true`
  (`OptionsCmpPost`, `Options.cmp`). `partial_cmp = Some(cmp)`.
- `Clone`/`Copy`: identity (`OptionsClonePost`).

## 11. `PatternError` — contract C9

- `pos: usize` and `msg: &'static str` are as C1 determines.
- `<PatternError as Error>::description(&self)` returns `self.msg` (`DescriptionPost`).
  `Error::source`/`cause` keep their default `None` and are excluded (`dyn Error`).

## 12. Totality and representation bounds

Every function in scope terminates without panicking on every input that meets its
premise:

| Function | Premise | Reason |
| --- | --- | --- |
| `Pattern::new`, `from_str` | `ValidStr p` (free) | Each index computation stays below `p.len() + 4 ≤ isize::MAX + 4 < usize::MAX`. No other bound is needed. |
| `matches`, `matches_with` | `ValidStr s` (free); `pat` from C1/C7 | Exponential time is allowed; termination is required. A `debug_assert!` or `unreachable!` that the extracted build keeps must be shown unreachable. |
| `escape` | `EscapePremise s := utf8Len (escape s) ≤ isize::MAX` | The output grows to `utf8Len s + 2·#{? * [ ]}` bytes. Beyond `isize::MAX` the `String` growth panics with capacity overflow, so the premise is necessary. |
| `as_str`, `MatchOptions::new`, derives | none | — |

Inputs of every size are included: the empty pattern (accepted, matches only `""`), the
empty string, and `usize`-sized positions.

## 13. Contract index (Lean names)

| Id | Lean | API |
| --- | --- | --- |
| C1 | `NewPost`, `Denotes`, `parse`, `Matches` | `Pattern::new`, `FromStr::from_str`, `matches_with`, `matches`, `as_str` |
| C2 | `EscapePost`, `escape` | `Pattern::escape` |
| C3 | `EscapeGuaranteeDoc`, `EscapeGuaranteeImpl` (C3′ `EscapeGuaranteeCaseSensitive`) | `escape` + `new` + `matches` |
| C4 | `OptionsNewPost`, `OptionsDefaultPost` | `MatchOptions::new`, `default` |
| C5 | `OptionsEqPost`, `OptionsCmpPost`, `OptionsClonePost` | derives on `MatchOptions` |
| C6 | `PatternEqPost`, `PatternCmpPost` | derives on `Pattern` |
| C7 | `PatternDefaultPost` | `Pattern::default` |
| C8 | `PatternClonePost` | `Pattern::clone` |
| C9 | `DescriptionPost` | `PatternError::description`, public fields |
| C10 | `EscapePremise`, `ValidStr` | totality premises |

Undocumented choices U1–U11 are listed with their reasons in
[spec-draft/NOTES.md](spec-draft/NOTES.md).

## Freeze and use by the proofs (added by the prover, 2026-12-15)

- The specification text above and `spec-draft/GlobSpec.lean` were not changed after the
  specification step. `proofs/GlobSpec.lean` (and the default profile's copy) are
  byte-identical to `spec-draft/GlobSpec.lean` (SHA-256
  `e59aa32b27e82bd076da10523dbab101b4967d72d11c88bfe2079aeaa05b96ba`).
- Adapted-profile representation: the add-only module `adapted.rs` (see
  `patches/adapted-module.patch`) passes `&str` arguments as `u32` code points of
  `s.chars()`. A theorem's premise `cps s = cpOf p` states that the slice holds the code
  points of the spec string `p`. `msg` is represented by `ErrorKindAdapted` (one variant per
  release constant). These are disclosed rewrites; their equivalence to the release bodies is
  supported by native differential tests only.
- Contracts proved (adapted), round 2: C1 errors and acceptance for `Pattern::new` and
  `FromStr` (`new_spec_api`: `Err(pos, msg)` iff `GlobSpec.parse` fails with the same
  `pos` and kind; `Ok` tokens are the release compilation `compileFrom` of the spec tokens; the message
  is established as its kind, the kind-to-constant mapping is native-tested only);
  C2 (`escape_api`, on the domain stated below); C3 on the spec (`escape_guarantee_doc`) and C3′ for every case-sensitive option
  value on the spec (`escape_guarantee_cs`) and the adapted bodies
  (`escape_roundtrip_api`), subject to the code-point and length premises below. C5 covers order. The
  matcher is proved equal to a transcription of the release algorithm (`matches_with_api`,
  `matches_refine`), and the `Denotes` part of C1 is proved only under the explicit premise that
  the spec tokens contain no `*`/`**` and `case_sensitive = true`
  (`matches_with_restricted_api`); in general it is refuted by checked Lean theorems and
  native reproducers for GLOB-001 (choice U2) and GLOB-002 (choice U4). Missing for a
  wider positive result: soundness of the release's `EntirePatternDoesntMatch` pruning in
  `matches_from`, the `**` collapsing/end-of-pattern behaviour, and case-insensitive
  matching in general (known to differ for ranges whose endpoints are not same-case letters).
  Representation premises used: `3·len < usize::MAX` (escape) and
  `len + 4 ≤ usize::MAX` (new), where `len` is the length of the code-point slice. Both hold
  for any Rust `&[u32]`, whose length is at most `isize::MAX / 4`. The escape premise is not
  the spec's `EscapePremise` (§12, UTF-8 length of the output); neither implies the other, so
  `escape_api` covers C2 only on its own domain.
- Not listed in the module doc of `adapted.rs`: `bool_cmp_adapted`,
  `match_options_cmp_adapted` and `match_options_partial_cmp_adapted` are hand-written
  expansions of the derived `Ord`/`PartialOrd` (which have no source body);
  `partial_cmp` is written as `Some(cmp)`, which equals the derive's field-wise
  `partial_cmp` for `bool` fields (checked natively on all 64 pairs).
