# anstyle-parse 1.0.1 default profile: results

## Local replay on 2026-12-23

The isolated offline run `default-1ebc7l06` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 22 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-1ebc7l06/result.json`
(SHA-256 `bca61179f620edc59918b5da11beb61224ccb98c51a7358894b5b45c6d5e1548`).

## Earlier evidence

Managed run `.work/runs/default-a0va8v5w` passed on `aarch64-apple-darwin` on 2026-12-15
with `PATH=/opt/homebrew/opt/rustup/bin:$PATH bash scripts/verify.sh --offline` from the
version root. It ran the native tests, regenerated `AnstyleParse.lean` byte for byte from
the unchanged release source (default features, `utf8`), rebuilt the Lean package with
standard Lake, audited the 22 theorems in `theorems.json` (only `propext`,
`Classical.choice` and `Quot.sound` allowed) and found identical input fingerprints
before and after (`inputs-before.json` SHA-256
`37646e0c0fa80360ae01ab9a95ab478d85ddcca6859d42250983aac37187ebfa`; `result.json`
SHA-256 `542e8bfc975ae23e9b980f09749f64e3f4e4b68e5e1a9507e2d23515175f2234`). The run
directory is local and ignored.

An earlier local run, `.work/runs/default-om622ovs` (2026-12-14), used
`.work/manual/verify-origin-tolerant.py` because the shared tool store's Aeneas `origin`
URL had been rewritten by another process. It is superseded by the run above, which used
the unmodified runner after the store was restored. Two intermediate passing runs on
2026-12-15 (`default-xedeq2sj`, `default-vqlykvps`, `default-fa856u59`) preceded the review fixes (API name
spelling for `ParamsIter::next`, prose and reproducer updates) and are superseded too.

Every theorem here is about an **unchanged release body**. Contracts are in
`specification.md` and `proofs/Specs.lean` (written before the proofs by a separate
specification role). Each mapped theorem requires the generated function to return
`ok` with the specified value.

## Mapped claims (`proofs.toml`, 15 entries)

| API | Theorem | Guarantee | Premise |
| --- | --- | --- | --- |
| `Params: Default` | `paramsDefault` | an empty parameter list with no open group | none |
| `Params: Clone` | `paramsClone` | returns an identical value | none |
| `Params::is_empty` | `paramsIsEmpty` | true exactly when there are no parameters | `ParamsRepr` (value built by the crate) |
| `Params: PartialEq` | `paramsEqSound` | `==` returns, and `true` implies equal parameter lists | `ParamsRepr` for both |
| `ParamsIter: Iterator::next` | `paramsNext` | yields the next parameter with its subparameters, then `None` forever; never panics | `IterAt` (iterator from `iter`, advanced by `next`) |
| `State`, `Action`, `AsciiParser`: `Default`, `Clone`, `PartialEq` | `stateDefault` … `asciiParserEq` (9 theorems) | `Ground` / `Nop` / unit default, identity clone, variant equality | none |
| `Parser<C>: Clone` | `parserClone` | returns an identical parser | `C::clone` returns its argument |

## Refuted contracts and records (not mapped)

| Contract | Theorem | Counterexample / actual behaviour | Finding |
| --- | --- | --- | --- |
| `Params::len` returns the number of parameters | `paramsLen_refuted` | groups `[[1,2]]`: `len` is 2. `paramsLenCountsValues`: `len` returns the number of values (parameters and subparameters). | ANSTYLE-PARSE-001 |
| `ParamsIter::size_hint` satisfies the `Iterator` contract | `paramsSizeHint_refuted` | groups `[[1,2]]` at the start: lower bound 2, one item. `paramsSizeHint`: it returns remaining values, not remaining items. | ANSTYLE-PARSE-001 |
| `PartialEq for Params` is equality of parameter lists | `paramsEq_refuted` | stale storage after `push(1)`/`clear()` vs `Params::default()`, both empty, compare unequal. `paramsEq_storage`: field-wise storage equality. Reachability of the stale value is shown natively, not in Lean. | ANSTYLE-PARSE-002 |

## Not covered in this profile

`Params::iter` and `IntoIterator for &Params` do not elaborate from release text (the
release `ParamsIter::new` argument named `params` shadows the Lean namespace `params`), so
they are covered only by the adapted profile. `Debug` impls, `Eq`/`Copy` markers,
`Utf8Parser` and its derives, `Parser::new`, `Parser::advance`, `state_change` and the
`TryFrom` conversions are not proved here; see the adapted profile, the Creusot profile
(`../../../creusot/`) and `../../../api-inventory.md`.

## Native observations (not proof)

`scripts/native-tests.sh` ran the release's own unit tests in the upstream path layout
(3 tests, including the `state::codegen::table` snapshot that checks `table.rs` against
the `generate_state_changes!` input) with default, all and no default features, and the
finding reproducers in `verification/native` (7 tests with default features, 3 without).
All passed; the reproducers assert the observed defects.
