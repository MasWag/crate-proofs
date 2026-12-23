# Creusot-profile contracts

The contracts are the frozen specification's (`../aeneas/profiles/adapted/specification.md`),
restated in Pearlite. The observation model is Creusot's: a `RenameRule` value is itself;
`&str` is viewed as its `Seq<char>`.

| Target | Contract | Status in this profile |
| --- | --- | --- |
| `<RenameRule as Default>::default` (release body) | D1: `ensures(result == RenameRule::None)` and `check(terminates)` | proved |
| `<RenameRule as PartialEq>::eq` (std derive) | D2: `result == (self.deep_model() == other.deep_model())` via creusot-std's `PartialEq` specification | open: the std-derived body has no contract |
| `<RenameRule as Clone>::clone` (std derive) | D3 | not expressible on the std derive (no-claim) |
| `apply_to_variant`, `apply_to_field` | V-*, F-* | blocked (no `IteratorSpec` for `CharIndices`/`Chars`) |
| `FromStr::from_str` | P1: `ensures(result == from_str_spec(rename_all_str@))`, where `from_str_spec` compares the scalar sequence with the six spellings (see `probes/from-str.patch`) | blocked (string-literal constants unsupported) |

No standard-library assumption is added beyond the stock creusot-std 0.14.0 models.
Excluded: derived `Debug` (formatter output not modelled), `Eq`/`Copy` markers, `PartialEq::ne`
and `Clone::clone_from` (provided by `core`).

## D1 follow-up

The unchanged constructor is a single constant expression. To match the
total-success claim in the Aeneas D1 theorem, the Creusot profile now
requests a termination check in addition to the original value guarantee.
The three blocker probes stay independent of this extra check on D1.
