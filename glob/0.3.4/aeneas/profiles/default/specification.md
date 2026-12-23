# Specification (default profile)

The default profile proves unchanged release bodies against the independent specification
in [../adapted/specification.md](../adapted/specification.md) (contracts C4 and C5), using a
byte-identical copy of its Lean model ([proofs/GlobSpec.lean](proofs/GlobSpec.lean), SHA-256
`e59aa32b27e82bd076da10523dbab101b4967d72d11c88bfe2079aeaa05b96ba`).

| API | Contract | Theorem |
| --- | --- | --- |
| `MatchOptions::new()` | C4: `{true, false, false}` (`GlobSpec.Options.new`) | `GlobDefaultProofs.match_options_new` |
| `<MatchOptions as Default>::default()` | C4: all `false` (`GlobSpec.Options.default`) | `GlobDefaultProofs.match_options_default` |
| `<MatchOptions as Clone>::clone` | C5: identity | `GlobDefaultProofs.match_options_clone` |
| `<MatchOptions as PartialEq>::eq` | C5: field-wise equality | `GlobDefaultProofs.match_options_eq` |

All are total-success statements (`∃ r, f x = ok r ∧ P r`) with no premise. The derived
`Ord`/`PartialOrd` release bodies call `Ord for bool`, which has no model in the pinned Aeneas
library (extraction emits it as an axiom); they are proved only on the adapted copy. Trusted: Charon/Aeneas
translation, the Aeneas library (`bool::default`), and the Lean kernel.
