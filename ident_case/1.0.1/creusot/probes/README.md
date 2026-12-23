# Creusot 0.14 blocker probes

Each patch is add-only against the release `src/lib.rs` (it uses the initial D1 value contract without the later termination check and omits the
`cfg(not(creusot))` exclusion of one item; `from-str.patch` also adds the P1 contract). Running
`python3.11 ../scripts/probe-blockers.py` stages each in a fresh neutral workspace and runs
`cargo creusot --only coma`. On 2026-12-15 all three failed to compile as recorded:

| Probe | Release method | Compiler result |
| --- | --- | --- |
| `apply-to-variant.patch` | `RenameRule::apply_to_variant` | ``the trait bound `std::str::CharIndices<'_>: creusot_std::prelude::IteratorSpec` is not satisfied`` |
| `apply-to-field.patch` | `RenameRule::apply_to_field` | ``the trait bound `std::str::Chars<'_>: creusot_std::prelude::IteratorSpec` is not satisfied`` |
| `from-str.patch` | `<RenameRule as FromStr>::from_str` | `Unsupported constant expression: "lowercase"` |

The probes also warn that these release calls have no contract (each would yield an impossible
precondition): `str::index` with a range, `str::to_ascii_lowercase`, `String::new`, `String + &str`,
`str::char_indices`, `str::chars`. Compilation stops at the first error, so later calls are not
reported. From a review of the creusot-std 0.14.0 sources, `char::is_uppercase`, `char::to_ascii_*`,
`String::push`, `str::replace` and `str::to_ascii_uppercase` also have no contract, and the call
through the generic `S: AsRef<str>` bound has no usable contract (creusot-std specifies only
`impl AsRef<str> for str`).

Getting past the iterator blocker requires a runtime adaptation (a local iterator type with a
trusted raw `next`, as in heck 0.5.0's Creusot profile); the literal blocker requires replacing
the string patterns. Both would change release code, so they were not pursued here. Byte-level
restatements of all three methods are proved in the Aeneas `adapted` profile.
