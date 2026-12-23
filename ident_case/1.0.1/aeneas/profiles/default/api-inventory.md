# Public API ledger — ident_case 1.0.1

Every public item of the release (`src/lib.rs`), with the tool used and its status.
"Release body" means a theorem about the unchanged crates.io source. "Adapted" means a
theorem about the add-only byte-level restatement in the Aeneas `adapted` profile, whose
correspondence to the release rests on native differential tests, not a formal
equivalence proof. Lean theorem names are in namespace `IdentCaseProofs`; the Creusot
profile is [`../../../creusot/`](../../../creusot/README.md).

| Public API | Tool | Status | Evidence / reason |
| --- | --- | --- | --- |
| `enum RenameRule` (7 variants) | Aeneas, Creusot | modelled | Translated constructor for constructor. |
| `<RenameRule as Default>::default` | Aeneas | **proved (release body)** | `default_is_none` (D1) |
| | Creusot | **proved (release body)** | `ensures(result == RenameRule::None)`, target `impl_Default_for_RenameRule/default` |
| `<RenameRule as PartialEq>::eq` (std derive) | Aeneas | **proved (release body)** | `eq_iff` (D2) |
| | Creusot | open | std-derived body reads discriminants through an uncontracted call (impossible precondition) and has no postcondition; `eq` and its refinement of creusot-std's `PartialEq` spec stay open |
| `<RenameRule as Clone>::clone` (std derive) | Aeneas | **proved (release body)** | `clone_id` (D3) |
| | Creusot | no claim | std-derived body without contract |
| `RenameRule::apply_to_variant` — `None`, `PascalCase`, `LowerCase` | Aeneas | **proved (adapted)**, total | `variant_none`, `variant_pascal`, `variant_lower` |
| `RenameRule::apply_to_variant` — `SnakeCase`, `ScreamingSnakeCase`, `KebabCase` | Aeneas | **proved (adapted)**, total | `variant_snake`, `variant_screaming_snake`, `variant_kebab`; for any classifier `U` that answers at each non-initial character start of the input; premise `2·len ≤ usize::MAX` |
| `RenameRule::apply_to_variant` — `CamelCase` | Aeneas | **refuted** (intended total contract) / **proved (adapted)** exact behavior | `not_intendedVariantCamel`, `variant_camel_empty_fails`, `variant_camel_non_ascii_fails`; `variant_camel_ok`/`variant_camel_fail`. Findings IDENTCASE-001, -002 |
| `RenameRule::apply_to_variant` — all rules | Aeneas | **proved (adapted)** | `variant_exact` |
| `RenameRule::apply_to_variant` (release body) | Aeneas | unproved (blocked) | `String`/`str` iteration, slicing and case functions have no Aeneas model |
| | Creusot | unproved (blocked) | `CharIndices` has no `IteratorSpec`; probe `creusot/probes/apply-to-variant.patch` |
| `RenameRule::apply_to_field` — `None`, `LowerCase`, `SnakeCase`, `PascalCase`, `ScreamingSnakeCase`, `KebabCase` | Aeneas | **proved (adapted)**, total, no premise | `field_none`, `field_lower`, `field_snake`, `field_pascal`, `field_screaming_snake`, `field_kebab` |
| `RenameRule::apply_to_field` — `CamelCase` | Aeneas | **refuted** / **proved (adapted)** exact behavior | `not_intendedFieldCamel`, `field_camel_empty_fails`, `field_camel_underscores_fails`, `field_camel_non_ascii_fails`; `field_camel_ok`/`field_camel_fail`. Findings IDENTCASE-001, -002 |
| `RenameRule::apply_to_field` — all rules | Aeneas | **proved (adapted)** | `field_exact` |
| `RenameRule::apply_to_field` (release body) | Aeneas | unproved (blocked) | as for `apply_to_variant` |
| | Creusot | unproved (blocked) | `Chars` has no `IteratorSpec`; probe `creusot/probes/apply-to-field.patch` |
| `<RenameRule as FromStr>::from_str` | Aeneas | **proved (adapted)** | `from_str_exact` (P1, all byte slices), `from_str_never_none` (P2) |
| `<RenameRule as FromStr>::from_str` (release body) | Aeneas | unproved (blocked) | translates, but `<str as PartialEq>::eq` is emitted as an `axiom` |
| | Creusot | unproved (blocked) | string-literal patterns: `Unsupported constant expression`; probe `creusot/probes/from-str.patch` |
| `<RenameRule as PartialEq>::ne` | — | excluded | Provided by `core::cmp::PartialEq` (`!self.eq(other)`); no crate body, not translated by Charon for this impl. |
| `<RenameRule as Clone>::clone_from` | — | excluded | Provided by `core::clone::Clone`; no crate body. |
| `Eq`, `Copy` (derived) | — | excluded | Marker traits without observable methods. |
| `<RenameRule as Debug>::fmt` (derived) | — | excluded | `core::fmt::Formatter` output is not modelled by either tool. |
| `S: AsRef<str>` dispatch, `String`/`&str` construction | — | trust boundary | The adapted functions take `&[u8]` and return `Vec<u8>`; outside the model. |
| `char::is_uppercase` (Unicode `Uppercase` table) | — | trust boundary | Abstracted as the classifier `U`; agreement with `char::is_uppercase` is checked natively only. |

Specification properties (model level, Aeneas/Lean): S1 `fromStrExact`, S2 `fromStrNeverNone`,
S3 `snakeLengthBound`, S4 `noUnderscoreOutputs`, S7 `idempotence`, S8
`asciiClassifierIndependence` proved. The [adapted profile](../adapted/api-inventory.md)
also audits S5 and S6 for well-formed ASCII identifiers with an ASCII-agreeing classifier
and S9 for successful model outputs on valid UTF-8 inputs. These are model properties
and add no release-body claims.

Native tests: the release's own 2 unit tests and 1 doctest pass in debug and release
(Aeneas default profile native steps, and the Creusot run's native step). Findings
reproducers in `verification/native` pass. They are not formal evidence.
