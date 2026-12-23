# ident_case 1.0.1 adapted-profile contracts

The specification designer wrote this document and the model
[proofs/IdentCaseSpec.lean](proofs/IdentCaseSpec.lean) independently of proof work. The
inputs were the checksum-pinned release source (`.work/source/src/lib.rs`, `README.md`,
`CHANGELOG.md`), the docs.rs page for 1.0.1, and the serde `rename_all` documentation the
rules were copied from. The designer did not read the adapted Rust source, the patches,
the generated Lean or any proof. The model is pure Lean 4 core (no Mathlib, no Aeneas)
and its `#guard` checks pass with Lean 4.35.0.

The document also states the three contracts for the `default` profile (`Default`,
`PartialEq::eq`, `Clone::clone`), so that the whole public API has one specification.

## What a theorem in this profile is about

The release bodies of `apply_to_variant`, `apply_to_field` and `FromStr::from_str` use
`str` slicing, `char_indices`, `chars`, `char::is_uppercase`, `str::to_ascii_*`,
`str::replace` and `str ==`. None of these extract, so this profile restates the three
bodies over UTF-8 bytes in an add-only module. A closed theorem here establishes a
contract for an adapted function:

- `adapted.apply_to_variant_adapted inst rule classifier variant`
- `adapted.apply_to_field_adapted rule field`
- `adapted.from_str_adapted s`

It establishes the release API only together with the release-correspondence obligations
below, which Lean does not check. A public API may be reported as verified through this
profile only with the correspondence obligations stated next to it.

## Observation model

- **Strings are byte lists.** A Rust `&str` argument is observed as `s.as_bytes()`, a
  list of byte values in `List Nat`. For an Aeneas `x : Slice Std.U8`, the observation is
  `bytes x := x.val.map (·.val)`. A returned `String` is observed as its bytes. For
  `out : alloc.vec.Vec Std.U8` this is `out.val.map (·.val)`.
- **Rules.** The model's `Rule` has the same seven constructors as `RenameRule`, with the
  same names. The proof lead supplies `toRule : RenameRule → Rule`. It must be the
  constructor-name bijection.
- **Outcomes.** The model gives an expected outcome `Option (List Nat)`. `some o` means
  the release returns a `String` with bytes `o`. `none` means the release panics. On the
  Lean side a panic is `fail _`. `div` is never acceptable. `from_str` returns
  `core.result.Result RenameRule Unit`. `Ok r` corresponds to `some (toRule r)` and
  `Err ()` corresponds to `none`. Both are `ok _` outcomes of the Lean function.
- **UTF-8.** `utf8Valid` is well-formed UTF-8 as defined by RFC 3629 and Unicode Table
  3-7: shortest form, no surrogates, nothing above U+10FFFF. It is the type invariant of
  `&str`. Every model function is defined on all byte lists. The release can only receive
  valid UTF-8.
- **Why bytewise definitions are exact.** On valid UTF-8, the following equalities hold.
  The release-correspondence obligation (item 3) covers them.
  - `str::to_ascii_lowercase` maps every byte through `asciiLower`, and
    `str::to_ascii_uppercase` maps every byte through `asciiUpper`.
  - `char::to_ascii_lowercase` and `char::to_ascii_uppercase` leave every non-ASCII
    character unchanged. Applying `asciiLower` or `asciiUpper` to each byte of a character
    gives the same bytes, because every byte of a multi-byte character is ≥ 0x80.
  - `str::replace('_', "-")` is `replaceByte 95 45`, because 0x5F never occurs inside a
    multi-byte character.
  - Comparing a `&str` with a string literal by `==`, as a `match` does, is equality of the
    two byte lists.
  - A character starts at offset `i` exactly when `i = 0` or byte `i` is not a
    continuation byte (`isCont`: 0x80..=0xBF).
- **Slicing.** `s[..1]` and `s[1..]` succeed exactly when `charBoundary1 s` holds. That
  is `str::is_char_boundary(1)`: the byte length is 1, or byte 1 exists and is not a
  continuation byte. For `s = ""` the condition is false, because 1 > len. It is also
  false when the first character has 2–4 bytes.

## Uppercase classifier abstraction (trusted boundary)

The snake-case rule calls `ch.is_uppercase()`, the Unicode `Uppercase` derived property.
This profile does not model the Unicode table. The adapted variant function takes a
classifier through `adapted.UppercaseAt C`. Its method `is_uppercase_at c s i` stands for
"the character that starts at byte offset `i` of `s` is `Uppercase`".

Contracts are stated for every pure classifier `U : List Nat → Nat → Bool`, under the
premise

```
ClassifierModels inst c U :=
  ∀ (s : Slice Std.U8) (i : Std.Usize),
    inst.is_uppercase_at c s i = ok (U (s.val.map (·.val)) i.val)
```

Each contract must hold for every `U`. The output may therefore depend on `U` only at the
offsets where the release asks: offsets `i > 0` where byte `i` starts a character. The
model's `snakeSep` consults `U` only there.

The following are trusted and not proved:

- A classifier instance used with real data answers `char::is_uppercase` at character
  starts. This is correspondence item 4.
- Any Unicode-table content. Theorems say nothing about which non-ASCII characters are
  uppercase.

Corollaries may assume `AgreesWithAsciiOnAscii U`. That is, at an offset that holds an
ASCII byte, `U` answers "is `A`..`Z`". `char::is_uppercase` has this property. The ASCII
classifier `asciiUpperAt` is the instance used in the `#guard` examples.

## Domain and representation premises

Premises are allowed only where this section allows them:

- **UTF-8 premise.** `utf8Valid (bytes s)` may be assumed in every `apply_to_variant`
  and `apply_to_field` contract, because it is the `&str` invariant. A theorem without it
  is stronger and is preferred. The `from_str` contract takes no premise and must hold on
  every byte slice.
- **Allocation premise.** In the model, `Vec.push` fails once the length would exceed
  `Usize.max`. Two cases arise:
  - Outputs no longer than the input: `None`, `PascalCase`, `LowerCase` and `CamelCase`
    variants, and every field rule. Their lengths are at most `s.length`, and a slice
    always has `s.length ≤ Usize.max`. These contracts take **no** length premise.
  - The `SnakeCase`, `ScreamingSnakeCase` and `KebabCase` variants. Their outputs have at
    most `2 · s.length` bytes (S3). These contracts may assume `2 * s.length ≤ Usize.max`.

  Rust bounds every allocation, and hence every `&str`, by `isize::MAX` bytes, and
  `2 · isize::MAX ≤ usize::MAX`. So the premise holds for every argument the release can
  receive. Assuming `s.length ≤ Isize.max` instead is acceptable if disclosed, since it
  implies the doubled bound. When the doubled output would exceed `isize::MAX`, the real
  release aborts with a capacity overflow or allocation failure. This is the memory
  regime, and it is outside the functional contract.
- No other premise is allowed. In particular, a contract may not assume the input is a
  Rust identifier, nonempty, ASCII, or already in Pascal or snake case.

## Intended contract

The intended contract comes from the documentation, the names and serde's intent:

- Both renaming methods return `String`. The documentation has no `# Panics` section and
  no stated precondition beyond "a `PascalCase` variant" or "a `snake_case` field". The
  signature accepts any `S: AsRef<str>`. The intended contract is therefore **total**:
  for every string the method returns a `String`. Even restricted to legal Rust
  identifiers, totality is expected. Identifiers are nonempty but may start with a
  non-ASCII letter (stable since Rust 1.53), and `__` is a legal identifier.
- For each rule, the shape of the output follows the serde `rename_all` style it names.
  The model gives the precise bytewise meaning, taken from the release where the
  documentation is silent. See [Ambiguities](#ambiguities-for-the-reviewer).
- `from_str` accepts exactly the serde spelling of each non-`None` variant and rejects
  everything else with `Err(())`. `Default` is the no-op rule `None`.

Wherever the release is total, the intended contract and the release behaviour coincide.
They differ only for `CamelCase`, in both methods. For that rule this document states
both the intended contract, which is expected to be refuted, and the exact behaviour,
which is to be proved.

## Contracts

The model functions are `variantSpec U r s`, `fieldSpec r s` and `fromStrSpec s`. Each
`Vxx`/`Fxx` contract below has the form: under the allowed premises, the Lean function
returns `ok out` and `bytes out` is the stated value. The exceptions are the `CamelCase`
contracts, which carry their own forms.

### Default profile (release bodies unchanged)

| Id | Function | Contract |
|----|----------|----------|
| D1 | `RenameRule.Insts.CoreDefaultDefault.default` | `= ok RenameRule.None` (`defaultSpec`). |
| D2 | `RenameRule.Insts.CoreCmpPartialEqRenameRule.eq a b` | Total for all `a b`: `∃ r, eq a b = ok r ∧ (r = true ↔ a = b)` (`eqSpec`). |
| D3 | `RenameRule.Insts.CoreCloneClone.clone a` | `= ok a` for all `a` (`cloneSpec`). |

### `apply_to_variant` — all seven rules

`s` is the input bytes. The classifier `U` enters only through `snakeBytes`.
`snakeBytes U s` is `s` with every byte mapped through `asciiLower`, plus one `_` (95)
inserted before each byte at an offset `i > 0` that is not a continuation byte and where
`U s i` holds.

| Id | Rule | Expected bytes | Total? | Premise |
|----|------|----------------|--------|---------|
| V-None | `None` | `s` | yes | UTF-8 (optional) |
| V-Lower | `LowerCase` | `s.map asciiLower` | yes | UTF-8 (optional) |
| V-Pascal | `PascalCase` | `s` | yes | UTF-8 (optional) |
| V-Camel | `CamelCase` | `lowerHead s` if `charBoundary1 s`, else panic | **no** | UTF-8 (optional) |
| V-Snake | `SnakeCase` | `snakeBytes U s` | yes | UTF-8 (optional), `2·len ≤ Usize.max` |
| V-Scream | `ScreamingSnakeCase` | `(snakeBytes U s).map asciiUpper` | yes | as V-Snake |
| V-Kebab | `KebabCase` | `replaceByte 95 45 (snakeBytes U s)` | yes | as V-Snake |

Notes:

- V-Scream uppercases the whole snake output, including ASCII letters that were never
  lowercase in the input. V-Kebab also replaces underscores that were already in the
  input, so `"Foo_Bar"` becomes `"foo--bar"`.
- **V-Camel, intended (I-V-Camel), expected to be REFUTED.** For every valid UTF-8 `s`,
  the function returns `ok out` with `bytes out = lowerHead s` (`variantIntended`).
  - Counterexample 1: `s = ""` (bytes `[]`). The release evaluates `""[..1]` and panics
    because byte index 1 is out of bounds.
  - Counterexample 2: `s = "Éclair"` (bytes `C3 89 …`), a legal Rust identifier. Byte 1
    is a continuation byte, so `[..1]` panics because 1 is not a char boundary.
  - The refutation theorem should be a closed `fail` on at least `[]`. Stating the
    `"Éclair"` case as well is recommended, because it refutes even the
    identifier-restricted reading.
- **V-Camel, actual (A-V-Camel), to be proved.** For every `s` under the optional UTF-8
  premise:
  - if `charBoundary1 (bytes s)`, then `∃ out, f = ok out ∧ bytes out = lowerHead (bytes s)`;
  - otherwise `∃ e, f = fail e`.

  The failure set is exactly `variantFails CamelCase s`: `s = []`, or `s.length ≥ 2` and
  `s[1]` is a continuation byte. On valid UTF-8, the release succeeds exactly when `s` is
  nonempty and its first character is ASCII.

**Combined exact theorem (recommended single statement, all seven rules).**
Assume `ClassifierModels inst c U`, the optional UTF-8 premise, and
`2 * s.length ≤ Usize.max` when `toRule rule ∈ {SnakeCase, ScreamingSnakeCase,
KebabCase}`. Then the outcome follows `variantSpec U (toRule rule) (bytes s)`:

- if it is `some o`, then `∃ out, apply_to_variant_adapted inst rule c s = ok out ∧ bytes out = o`;
- if it is `none`, then `∃ e, apply_to_variant_adapted inst rule c s = fail e`.

Together with the refutation of I-V-Camel, this covers the variant API.

### `apply_to_field` — all seven rules

`pascalField s` is computed in three steps:

1. Split `s` at every `_` into the `k + 1` maximal underscore-free pieces, with empty
   pieces included (`List.splitOn 95`).
2. ASCII-uppercase the first byte of each piece (`upperHead`).
3. Concatenate.

Every underscore disappears, and so do the empty pieces that leading, trailing or doubled
underscores produce.

| Id | Rule | Expected bytes | Total? | Premise |
|----|------|----------------|--------|---------|
| F-None | `None` | `s` | yes | UTF-8 (optional) |
| F-Lower | `LowerCase` | `s` (identity, not a lowercase map) | yes | UTF-8 (optional) |
| F-Pascal | `PascalCase` | `pascalField s` | yes | UTF-8 (optional) |
| F-Camel | `CamelCase` | `lowerHead (pascalField s)` if `charBoundary1 (pascalField s)`, else panic | **no** | UTF-8 (optional) |
| F-Snake | `SnakeCase` | `s` | yes | UTF-8 (optional) |
| F-Scream | `ScreamingSnakeCase` | `s.map asciiUpper` | yes | UTF-8 (optional) |
| F-Kebab | `KebabCase` | `replaceByte 95 45 s` | yes | UTF-8 (optional) |

- **F-Camel, intended (I-F-Camel), expected to be REFUTED.** For every valid UTF-8 `s`,
  the function returns `ok out` with `bytes out = lowerHead (pascalField s)`
  (`fieldIntended`). Counterexamples:
  - `""`: the pascal form is empty.
  - `"_"` and `"__"`: the pascal form is empty, and `__` is a legal Rust identifier.
  - `"é"` and `"_é"`: the pascal form starts with a two-byte character.

  The refutation theorem should be a closed `fail` on at least `[]`. Stating `"__"` is
  recommended, because it is an identifier.
- **F-Camel, actual (A-F-Camel), to be proved.**
  - If `charBoundary1 (pascalField (bytes s))`, then `∃ out, f = ok out ∧ bytes out =
    lowerHead (pascalField (bytes s))`.
  - Otherwise `∃ e, f = fail e`.

  The failure set is exactly `fieldFails CamelCase s`. On valid UTF-8 these are the inputs
  that consist only of underscores, including `""`, and the inputs whose first
  non-underscore character is non-ASCII.

**Combined exact theorem (recommended).** No length premise and no classifier are
involved. The outcome of `apply_to_field_adapted rule s` follows
`fieldSpec (toRule rule) (bytes s)` in the same `some`/`none` ↦ `ok`/`fail` form as for
variants.

### `FromStr::from_str`

**P1 (total, exact; no premise; all byte slices).** For every `s : Slice Std.U8`:

- if `fromStrSpec (bytes s) = some r`, then
  `from_str_adapted s = ok (core.result.Result.Ok r')` with `toRule r' = r`;
- if `fromStrSpec (bytes s) = none`, then
  `from_str_adapted s = ok (core.result.Result.Err ())`.

Exactly six byte strings are accepted, by case-sensitive byte equality:

| Spelling | Result |
|----------|--------|
| `lowercase` | `LowerCase` |
| `PascalCase` | `PascalCase` |
| `camelCase` | `CamelCase` |
| `snake_case` | `SnakeCase` |
| `SCREAMING_SNAKE_CASE` | `ScreamingSnakeCase` |
| `kebab-case` | `KebabCase` |

Every other input gives `Err(())`. That includes `""`, `none`, `None`, `UPPERCASE`,
`SCREAMING-KEBAB-CASE`, `Lowercase`, trailing whitespace, and invalid UTF-8.

The following are parts of P1 that a theorem may state separately:

- **P2 (no `None`).** No input parses to `RenameRule::None`. So `default()` is never the
  result of `from_str`. This is model fact S2 lifted to the function.
- **P3 (injective and exhaustive).** Each non-`None` rule has exactly one accepted
  spelling, `ruleName r`, and distinct spellings give distinct rules. This is model fact
  S1.

### Secondary (optional) properties

These are stated over the model only, as `Prop` definitions in `IdentCaseSpec.lean`.
They hold of the release behaviour and help a reader. They are **not** API contracts, and
proving them is optional.

| Id | Name | Statement |
|----|------|-----------|
| S1 | `FromStrExact` | `fromStrSpec s = some r ↔ ruleName r = some s`. |
| S2 | `FromStrNeverNone` | `fromStrSpec s ≠ some None`. |
| S3 | `SnakeLengthBound` | `(snakeBytes U s).length ≤ 2 · s.length`. This justifies the allocation premise. |
| S4 | `NoUnderscoreOutputs` | The output of field `PascalCase` has no `_`, and neither does the output of variant `KebabCase`. |
| S5 | `SnakePascalRoundTrip` | For a well-formed ASCII snake identifier (`isSnakeIdent`) and an ASCII-agreeing `U`, variant `SnakeCase` of field `PascalCase` of `s` is `s`. |
| S6 | `PascalSnakeRoundTrip` | For a well-formed ASCII Pascal identifier (`isPascalIdent`) and an ASCII-agreeing `U`, field `PascalCase` of variant `SnakeCase` of `s` is `s`. |
| S7 | `Idempotence` | `asciiLower`/`asciiUpper` maps and `pascalField` are idempotent on all inputs. `snakeBytes` is idempotent on ASCII input with an ASCII-agreeing `U`. |
| S8 | `AsciiClassifierIndependence` | On ASCII input, `variantSpec` is the same for every ASCII-agreeing `U`. |
| S9 | `Utf8Preserved` | Every non-panicking output of valid UTF-8 input is valid UTF-8. This justifies the `String` boundary. |

Notes on these properties:

- S5 fails without the well-formedness premise: `"a_1"` gives `"A1"` and then `"a1"`.
- S7 fails for `snakeBytes` on non-ASCII input. `"ÉÉ"` becomes `"É_É"` and then `"É__É"`
  under the real classifier.

## Excluded APIs and boundaries

- **Derived `Debug`.** Its output goes through `core::fmt::Formatter`, which is not
  modelled. It is not covered.
- **`PartialEq::ne`.** Core provides it as `!eq`. It is not a crate body. D2 covers `eq`.
- **`Eq` and `Copy`.** These are marker traits with no body. `Copy` adds no observable
  behaviour beyond D3.
- **Generic `S: AsRef<str>` dispatch and `String` construction.** That is `as_ref`,
  `to_owned`, `String + &str`, `String::new`, `String::push`, `str::to_ascii_*`,
  `str::replace`, and the `str` view of the result. These are the byte-model boundary,
  covered by the correspondence obligations and not by Lean.
- **The `str::parse::<RenameRule>` entry point and `&str` input to `from_str`.** These
  reach the adapted function only through the byte view.
- **Unicode `char::is_uppercase` table content.** This is the classifier abstraction
  above.
- **The unit tests in `mod tests`.** They are native tests, not formal proof. They appear
  in the model only as `#guard` sanity checks.

## Release correspondence

These obligations are separate from the Lean proofs. Native differential testing is
evidence for them, not proof.

1. **Patch identity.** The adapted module is add-only on the checksum-pinned release. It
   is recorded as a patch and checked byte-for-byte before extraction.
2. **Body correspondence.** Each adapted function names the release span it restates
   (`apply_to_variant`, `apply_to_field`, `from_str`) and lists every substitution. The
   internal calls `SnakeCase.apply_to_variant` (from `ScreamingSnakeCase` and
   `KebabCase`) and `PascalCase.apply_to_field` (from `CamelCase`) must stay
   compositions of the same restated computation.

   Panic behaviour must not change. The only release panics are the two `[..1]` slices,
   and the adaptation must neither add nor remove a failing operation. A failure from
   `Vec.push` capacity that the release does not have is allowed only where the
   allocation premise excludes it.
3. **Bytewise equalities.** The equalities listed under the observation model hold on
   valid UTF-8. These are ASCII case maps, `replace` of an ASCII byte, `str ==` as byte
   equality, character starts as non-continuation bytes, and `[..1]` validity as
   `charBoundary1`.
4. **Classifier.** A real classifier instance answers `char::is_uppercase` for the
   character starting at each offset `i > 0` that starts a character.
5. **Differential evidence.** Compare the release API, with panics caught, against
   `variantSpec` with the real `char::is_uppercase` classifier, and against `fieldSpec`
   and `fromStrSpec`.
   - Use all strings up to a stated length over an alphabet containing at least
     `A a Z z 0 _ -`, a two-byte uppercase letter (`É`), a two-byte lowercase letter
     (`é`), and a three- or four-byte character.
   - Add the six accepted spellings and near misses for `from_str`.
   - Run debug and release builds.

   The designer ran a spot check during specification. All `#guard` inputs outside the
   release tests were run natively against the release. These were `HTTPServer`,
   `Foo_Bar`, `FooÉclair`, `aÉ`, `""`, `É`, `Éclair`, `_`, `__`, `é`, `_é`, `a_é`, `Foo`,
   `a_` and the `from_str` near misses, and all of them agreed with the model, including
   every panic. This spot check is not the required evidence.

## Coverage ledger (core algorithms)

| Algorithm | Release site | Contract |
|-----------|--------------|----------|
| Snake insertion: per-character separator by classifier, ASCII lowercase | `apply_to_variant` `SnakeCase` | V-Snake |
| Snake then uppercase or hyphenate | `ScreamingSnakeCase`, `KebabCase` | V-Scream, V-Kebab |
| Lowercase first byte with `[..1]`/`[1..]` slicing | `apply_to_variant` `CamelCase` | A-V-Camel, refutes I-V-Camel |
| Underscore split, capitalize, concatenate | `apply_to_field` `PascalCase` | F-Pascal |
| Pascal then lowercase first byte with `[..1]` slicing | `apply_to_field` `CamelCase` | A-F-Camel, refutes I-F-Camel |
| ASCII case maps and `_`→`-` | `LowerCase` variant, `ScreamingSnakeCase` and `KebabCase` fields | V-Lower, F-Scream, F-Kebab |
| Identity rules | `None`/`PascalCase` variant, `None`/`LowerCase`/`SnakeCase` field | V-None, V-Pascal, F-None, F-Lower, F-Snake |
| String-to-rule table | `FromStr::from_str` | P1 (P2, P3) |
| Derived and trivial impls | `Default`, `PartialEq::eq`, `Clone` | D1–D3 (default profile) |

Builder or state proofs do not count toward any row. Each row needs a theorem about the
adapted or default function that names the stated model function.

## Ambiguities for the reviewer

1. **CamelCase totality.** Nothing documents that `CamelCase` panics, and the return type
   suggests totality. The release panics in both methods. For variants it panics on `""`
   and on a non-ASCII first character. For fields it panics on all-underscore input and on
   a non-ASCII first non-underscore character. This document treats totality as intended
   and the panics as release defects to be refuted (I-V-Camel, I-F-Camel). A reviewer
   who reads "PascalCase variant" as an ASCII-only, nonempty precondition would call
   I-V-Camel out of scope. The `"__"` counterexample still refutes I-F-Camel under the
   identifier reading.
2. **ASCII-only case conversion with Unicode-aware separators.** `SnakeCase` inserts `_`
   before any Unicode-uppercase character but lowercases only ASCII. So `"FooÉclair"`
   becomes `"foo_Éclair"`, and its `ScreamingSnakeCase` is `"FOO_ÉCLAIR"`. `LowerCase` is
   `to_ascii_lowercase`. The serde documentation names styles without fixing the
   treatment of non-ASCII text, so the release behaviour is specified.
3. **Field rules assume snake_case input.** `LowerCase` and `SnakeCase` are identities on
   fields, so `"Foo"` stays `"Foo"`. The variant rules assume PascalCase input: existing
   underscores are kept, so `KebabCase` turns `"Foo_Bar"` into `"foo--bar"`. Acronyms are
   split per letter: `"HTTPServer"` becomes `"h_t_t_p_server"`. All of these match
   serde's `RenameRule` at the time it was copied, and they are specified as the release
   behaves.
4. **Field `PascalCase` is lossy.** It drops leading, trailing and doubled underscores
   (`"_leading_under"` becomes `"LeadingUnder"`, a release test). An underscore before a
   digit is lost: `"a_1"` becomes `"A1"`. That is why S5 needs `isSnakeIdent`.
5. **`from_str` spellings.** Current serde documentation also lists `UPPERCASE` and
   `SCREAMING-KEBAB-CASE`. Version 1.0.1 has no such variants and rejects both. `None`
   has no spelling, so `Default` is unreachable through `from_str`. Matching is exact and
   case-sensitive. The crate has no `Display`, so the API has no rule-to-string round
   trip. `ruleName` is a model helper only.
6. **The Unicode `Uppercase` property is not `Lu`.** It includes `Other_Uppercase` (for
   example Ⓐ and Ⅰ) and excludes titlecase letters (ǅ). The classifier abstraction leaves
   this to the trusted boundary. Theorems hold for any classifier.
7. **The `Vec.push` capacity model** makes an allocation premise necessary only for the
   three growing variant rules. If a proof needs a length premise on any other contract,
   that is a deviation and must be reported.
