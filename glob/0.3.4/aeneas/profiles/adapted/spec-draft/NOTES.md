# Undocumented choices and candidate findings — glob 0.3.4

The specification agent wrote these notes on 2026-12-14 from the locked release source in
`.work/source`. The candidates below have no record under `verification/findings/` and have
not been reported upstream.

## Native differential probe

This was a throwaway check, not a proof. It is not kept in the repository.

- Setup: `rustc 1.100.0 -O --edition 2021` compiled the untouched release `src/lib.rs` as
  an rlib, in the session scratchpad, without Cargo and without any inherited
  `.cargo/config.toml`. A driver printed the release results, and the functions of
  `GlobSpec.lean`, run with `lean --run`, were compared against them.
- Parsing (`Pattern::new`): every pattern of length ≤ 5 over the alphabet
  `a A / . * ? [ ] ! -`, 111,111 patterns in all. There were 0 mismatches in
  acceptance, `pos` or `msg`. The general error-position rule (U1) agrees with the release
  everywhere in that space.
- `escape`: the same 111,111 inputs gave 0 mismatches.
- `matches_with`: 400,000 random triples. The patterns were valid patterns from that space
  plus 12 hand-picked ones; the strings had length ≤ 5 over `a A / . - b z`; all 8 option
  values were used. There were 2,515 mismatches. Every one belongs to class N1 or N2 below,
  and none came from the release's `EntirePatternDoesntMatch` pruning.

## Undocumented choices

Each choice below is fixed in the spec. If the release behaves differently, the prover
reports the mismatch rather than adopting the release behaviour.

| Id | Choice | Reason | Release agrees? |
| --- | --- | --- | --- |
| U1 | Error positions: the leftmost offending construct reports the error. A run of three or more `*` at `k` gives `k+2`. A `**` at `k` that is not at a component start gives `k−1`. A `**` at a component start followed by something other than `/` gives `k+2`. An unclosed `[` at `k` gives `k`. | The documentation says only "approximate". Each rule generalises the release-test instances (`a/*****`→4, `a**b`→0, `a/bc**`→3, `a/b**c**d`→2, `a/**b`→4, `abc[…`→3). | Yes (probe) |
| U2 | Case-insensitive bracket sets are closed under ASCII case equivalence: `d` matches when some ASCII case variant of `d` is a member. A reversed range is empty in every mode. | The field doc says matching "only considers upper/lower case relationships between ASCII characters". The documentation gives no endpoint condition, and the closure reading is the only one that treats every range the same way. | No, see N1 |
| U3 | A bracket body is read from left to right, and `x-y` forms a range whenever possible: `[a-c-e]` = {a–c, `-`, e}; `[]-a]` = range `]`–`a`; `[--0]` = range `-`–`0`. | POSIX leaves `[a-c-e]` undefined. Reading from the left keeps the documented `-`-at-start/end rule and `]`-first rule. | Yes (probe) |
| U4 | A `/` written after `**` is a literal that must be matched. `**/` (as `recDir`) matches a string that is empty or ends with `/`. A trailing `**` (as `recAll`) matches any remainder. A `/` before `**` is an ordinary literal, so `a/**` does not match `a`. | "`**` must form a single path component": the separators around it are ordinary pattern characters. | No for `**/` at the end of a pattern, see N2 |
| U5 | `require_literal_separator` does not restrict `**`. | The flag's doc lists only `*`, `?`, `[...]`. `glob_with` forces the flag on and still uses `**` to cross directories. | Yes (probe) |
| U6 | `Pattern` equality and order are those of `as_str()`, compared by Unicode scalar value. That equals UTF-8 byte order. | The fields are private, and every other field is a function of the original string. | Assumed; not probed |
| U7 | A lone `]`, and `!`, `-`, `\` outside brackets, are literals. | The `Pattern` doc lists `]` among the metacharacters but gives it no meaning outside a set and does not call it invalid. | Yes (probe) |
| U8 | `[!...]` counts as `[...]` for `require_literal_separator` and `require_literal_leading_dot`. | Both flag docs say "`[...]`" to mean bracket expressions in general. | Yes (probe) |
| U9 | Whether a `.` is leading depends on the input string: index 0, or right after `/`. `*` without `require_literal_separator` may cross `/`, but the leading-dot check still applies after each `/`. | The doc: "paths that contain components that start with a `.`". | Yes (probe) |
| U10 | The escape guarantee is stated for `MatchOptions::new()`, as documented, and strengthened to every option value with `case_sensitive = true`. | Under `case_sensitive = false`, `escape("a")` also matches `"A"`, so the guarantee cannot hold there. That is expected, not a finding. | — |
| U11 | `Pattern::default()` has the view of `Pattern::new("")`. | It is a derived `Default` with an empty string and no tokens, and nothing documents it. | Yes (native `==`) |

## Candidate findings

### N1. Case-insensitive ranges ignore case unless both endpoints are ASCII letters

- Documented contract: with `case_sensitive: false`, upper/lower case relationships between
  ASCII characters are ignored (`MatchOptions::case_sensitive` field doc).
- Inputs: options `{ case_sensitive: false, .. }`.
  - `[0-Z]` against `"a"`: spec true (`A` ∈ `0`–`Z`), release false.
  - `[Z-a]` against `"z"`: spec true (`Z` is in range), release false.
  - `[]-a]` against `"A"`: spec true (`a` is in range), release false.
  - `[a-C]` against `"b"`: spec false (the range is reversed and empty), release true.
    The release lower-cases the endpoints into `a`–`c`.
- Cause, from source inspection: `in_char_specifiers` folds case only when both endpoints
  are ASCII letters, and it compares the lower-cased endpoints. A `FIXME` there references
  issue #1347.
- Severity: low. Ranges that mix letters and non-letters are rare. All four cases were
  confirmed natively.

### N2. A `/` after a trailing `**` is ignored when matching strings

- Inputs, default options:
  - `Pattern::new("**/").matches("abc")` is true; the spec says false because the input has
    no `/`.
  - `Pattern::new("a/**/").matches("a/b")` is true; the spec says false. `"a/b/"` is true in
    both.
- Cause: the separator after `**` is absorbed into the recursive token. At the end of the
  pattern, that token then matches any remainder. Confirmed natively.
- Relevance: `glob()` splits components itself and handles a trailing `/` through
  `require_dir`, so only direct `Pattern` users observe this. The documentation does not
  settle the case, so it is reported as a mismatch against choice U4. It is not a refutation
  of a documented sentence.

### N3. `glob`/`glob_with` reject patterns that `Pattern::new` accepts (excluded API)

- Inputs:
  - `glob("[/]")` gives `Err(pos 0, "invalid range pattern")`, although
    `Pattern::new("[/]")` is `Ok`.
  - `glob("a/[b/]")` gives `Err(pos 0, …)`. The `[` is at character index 2 of the pattern.
  - `glob("x[!/]y")` gives `Err(pos 1, …)`.
- Documented contract: `glob_with` "accepts Unix shell style patterns as described by
  `Pattern::new(..)`" and returns an error "if the pattern is invalid".
- Cause: the pattern is re-split at every `/`, brackets included, and each piece is compiled
  again. `pos` is then relative to the piece. Confirmed natively.
- This lies outside the formal scope, because filesystem walking is excluded. It is recorded
  for the report.

### N4. Minor documentation and diagnostic notes (informational)

- `GlobError` overrides the deprecated `Error::cause` but not `Error::source`, so `source()`
  returns `None`. This comes from source inspection only and is excluded (`dyn Error`).
- `html_root_url` names 0.3.1, and the README suggests `glob = "0.3.2"`. These are stale
  metadata with no behavioural effect.

## Prover-facing remarks (no findings)

- The release keeps `debug_assert!(follows_separator)` for the recursive token and an
  `unreachable!()` in `matches_from`. If the extracted build keeps them, totality (spec §12)
  requires showing they cannot be reached.
- The release collapses consecutive `**` tokens only when more than one token precedes them
  (`tokens_len > 1`). The spec needs no collapsing: `recDir recDir` and `recDir` denote the
  same strings. Any difference is internal.
