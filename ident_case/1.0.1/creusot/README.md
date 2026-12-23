# ident_case 1.0.1 with Creusot

This profile checks the unchanged release bodies with the unmodified Creusot 0.14.0
release. It was added to try the string methods that the Aeneas profiles could not
translate from release code. Read the [specification](specification.md), the
[source correspondence](correspondence.md) and the [blocker probes](probes/README.md)
before the [results](results.md).

**Outcome.** `<RenameRule as Default>::default` is proved on the release body
(`result == RenameRule::None`, with termination checked). The three string methods cannot be translated by
Creusot 0.14 without changing release code:

- `apply_to_variant` and `apply_to_field`: their `for` loops iterate `str::CharIndices`
  and `str::Chars`, which have no `IteratorSpec` model, and Rust's orphan rule prevents
  adding one outside `creusot-std`. Their other `str`/`String` calls (`index` by range,
  `to_ascii_lowercase`, `String::new`, `+`, `char_indices`, `chars`, …) also have no contract.
- `FromStr::from_str`: its `match` on string literals is rejected
  (`Unsupported constant expression: "lowercase"`).

The derived `PartialEq::eq` and `Clone::clone` come from std's derives. The derived `eq` body
reads the enum discriminants through a call that has no creusot-std contract (an impossible
precondition) and has no postcondition, so `eq` and its trait refinement stay open; the derived
`clone` has no contract (no claim). Attaching contracts would require replacing the release derive. They, `Default::default`, and byte-level restatements of the three
string methods are proved with Aeneas (see `../aeneas/profiles/*/results.md`).

## Reproduction

With the pinned Creusot 0.14.0 installation (`CREUSOT_DATA_HOME`, default
`~/.local/share/creusot-v0.14.0/data`) and `/opt/homebrew/opt/rustup/bin` on `PATH`,
from this directory:

```sh
python3.11 scripts/verify.py          # proof run (fresh neutral workspace)
python3.11 scripts/probe-blockers.py  # blocker probes (expected compile failures)
```
