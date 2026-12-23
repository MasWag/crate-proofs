# Adapted-profile inventory — ident_case 1.0.1

The adapted profile proves contracts for functions of the add-only module
`src/adapted.rs` (patches in [patches/](patches/), applied to the unchanged release by
[scripts/prepare-source.py](scripts/prepare-source.py)). The release API ledger, with
status per rule, is in [../default/api-inventory.md](../default/api-inventory.md).

| Adapted function (extracted) | Restates release API | Contract theorems (`IdentCaseProofs.`) |
| --- | --- | --- |
| `apply_to_variant_adapted` | `RenameRule::apply_to_variant` (byte view, classifier `UppercaseAt` for `char::is_uppercase`) | `variant_none`, `variant_lower`, `variant_pascal`, `variant_camel_ok`, `variant_camel_fail`, `variant_snake`, `variant_screaming_snake`, `variant_kebab`, `variant_exact`; refutations `not_intendedVariantCamel`, `variant_camel_empty_fails`, `variant_camel_non_ascii_fails` |
| `apply_to_field_adapted` | `RenameRule::apply_to_field` | `field_none`, `field_lower`, `field_snake`, `field_pascal`, `field_camel_ok`, `field_camel_fail`, `field_screaming_snake`, `field_kebab`, `field_exact`; refutations `not_intendedFieldCamel`, `field_camel_empty_fails`, `field_camel_underscores_fails`, `field_camel_non_ascii_fails` |
| `from_str_adapted` | `<RenameRule as FromStr>::from_str` | `from_str_exact`, `from_str_never_none` |
| helpers (`ascii_lower`, `ascii_upper`, `is_char_start`, `is_char_boundary`, `copy_bytes`, `to_ascii_lowercase`, `to_ascii_uppercase`, `replace_underscore`, `lower_first`, `snake_variant`, `pascal_field`, `bytes_eq`) | internal helpers (public in `src/adapted.rs`, not release API) | helper specs in `Proofs/Basic.lean`, `Proofs/Loops.lean`, `Proofs/Funs.lean` (not API claims) |
| `StdUppercase` (classifier instance) | `char::is_uppercase` | not extracted; trusted, checked natively (`classifier_matches_char_indices`) |

Model facts (spec-level, not API claims): `fromStrExact` (S1), `fromStrNeverNone` (S2),
`snakeLengthBound` (S3), `noUnderscoreOutputs` (S4), `idempotence` (S7), `asciiClassifierIndependence` (S8), `classifierModels_of_global` (the specification's global classifier premise implies the local one used by the contracts), `pfold_pascalField` (the PascalCase fold equals the
specification's `splitOn` form).
The supplementary model theorems are audited separately from adapted API claims.

- S5 and S6 in `Proofs.RoundTrip` establish `snakePascalRoundTrip` and
  `pascalSnakeRoundTrip` under `AgreesWithAsciiOnAscii U` and respectively
  `isSnakeIdent` and `isPascalIdent`.
- S9 in `Proofs.Utf8` establishes `utf8Preserved` for successful `variantSpec`
  and `fieldSpec` outputs on valid UTF-8 inputs, for any classifier.

Release correspondence evidence (native, not formal): `cargo test` (debug and `--release`) in
`.work/adapted` runs `byte_helpers_match_std` (all 256 bytes), `classifier_matches_char_indices`
and `adapted_matches_release` (all 7 rules × both methods on 14,456 test inputs (14,450 distinct strings): the empty string, every string of
length 1 to 3 over a 24-symbol ASCII/Unicode alphabet plus fixed cases, including panics) and
`from_str` on the same strings.
