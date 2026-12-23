# anstyle-parse 1.0.1 — `default` profile specification

This profile targets unchanged release bodies. The Lean statements are in
`proofs/Specs.lean` (namespace `AnstyleParseSpec`). Each contract is a `def … : Prop`.
Nothing in this file claims a proof. The parser state machine, `Parser::advance`, the
state table and `Params::iter` are specified in the `adapted` profile
(`../adapted/specification.md`), because their release text does not translate.

## Scope

- Source: crates.io `anstyle-parse` 1.0.1, unchanged (`.work/source`, pinned by
  `source.lock.json`).
- Features: default features only (`utf8`). The `core` feature is off, so `osc_raw` is an
  `alloc::vec::Vec<u8>`.
- Target: `aarch64-apple-darwin`.
- Generated model: `proofs/Generated/aarch64-apple-darwin/AnstyleParse.lean`.
- Functions in this profile: `Params::len`, `Params::is_empty`, `ParamsIter::next`,
  `ParamsIter::size_hint`, the derived `Default`/`Clone`/`PartialEq` of `Params`,
  `State`, `Action` and `AsciiParser`, and the derived `Clone` of `Parser<C>`.

## Observables and models

### Parameter groups

A CSI or DCS parameter string is a list of *parameter groups*. A group is a parameter
followed by its subparameters. It is a nonempty list of `u16` values. In Lean the values
are natural numbers (`List (List Nat)`).

The public observations of a `Params` value are `len`, `is_empty`, `iter` (with
`IntoIterator for &Params`) and `Debug`. `iter` yields one slice per group.

`Params` has private fields. The representation invariant `ParamsRepr p gs` relates a
`Params` value `p` to the groups `gs` it stores:

- every group is nonempty;
- `p.len` equals the total number of values in `gs`, and this is at most 32;
- the first `p.len` slots of `p.params` hold the flattened groups;
- for each group, the slot of `p.subparams` at the group's start offset holds the group
  length.

Value slots beyond `len` and count slots at subparameter positions are unconstrained.
They hold stale data after a `clear`. The field documentation says count slots at
subparameter positions are always `0`. The code does not maintain that, and no public
observation depends on it, so the invariant does not require it.

`ParamsOpen p gs k` adds the open-group counter. `p.current_subparams = k`. When
`k ≠ 0`, the last group has `k` values and is still open for subparameters. Every
`Params` reachable through the crate satisfies `ParamsOpen` for exactly one `gs` and `k`.
Public contracts take `ParamsRepr` as their premise. `Params` values handed to a
performer may have an open group when the 32-value limit was reached (see the adapted
specification).

`IterAt it gs k` describes an iterator over a `Params` storing `gs`, positioned before
group `k` (`k ≤ gs.length`). Its index equals the start offset of group `k`. Iterators
created by `iter` and advanced by `next` satisfy it.

## Contracts

All contracts are total-success statements: the generated function returns `ok`.

### Params

| Lean name | Contract |
|---|---|
| `Params_default_spec` | `Params::default()` stores no groups and no open group (`ParamsOpen p [] 0`). |
| `Params_clone_spec` | `clone` returns an identical value. |
| `Params_len_counts_parameters` | For `ParamsRepr p gs`, `len` returns `gs.length`, the number of parameters. Suspected violation V1. |
| `Params_len_counts_values` | For `ParamsRepr p gs`, `len` returns the total number of values. Alternative reading (see design log); not a substitute for the previous line. |
| `Params_is_empty_spec` | `is_empty` returns `gs = []`. Both readings of `len` agree here because groups are nonempty. |
| `Params_eq_spec` | For `ParamsRepr p gp` and `ParamsRepr q gq`, `p == q` returns `gp = gq`. Suspected violation V3. |
| `Params_eq_sound` | One direction of `Params_eq_spec`: `p == q` implies `gp = gq`. |

### ParamsIter

| Lean name | Contract |
|---|---|
| `ParamsIter_next_spec` | From `IterAt it gs k`: if `k < gs.length`, `next` returns `Some(s)` with `s = gs[k]` and an iterator at `k + 1`; otherwise it returns `None` and an iterator still at `k`. The borrowed `Params` is unchanged. Repeating `next` from `iter()` therefore yields exactly `gs`, then `None` forever. |
| `ParamsIter_size_hint_spec` | From `IterAt it gs k`, `size_hint` returns `(lo, hi)` with `lo ≤ gs.length - k` and, if `hi = Some(u)`, `gs.length - k ≤ u`. This is the `Iterator::size_hint` contract. Suspected violation V2. |

### State, Action, AsciiParser derives

| Lean name | Contract |
|---|---|
| `State_default_spec` | `State::default()` is `Ground`. |
| `State_clone_spec` | `clone` returns the same variant. |
| `State_eq_spec` | `==` is variant equality. |
| `Action_default_spec` | `Action::default()` is `Nop`. |
| `Action_clone_spec` | `clone` returns the same variant. |
| `Action_eq_spec` | `==` is variant equality. |
| `AsciiParser_default_spec` | `AsciiParser::default()` returns the unit value. |
| `AsciiParser_clone_spec` | `clone` returns the unit value. |
| `AsciiParser_eq_spec` | `==` returns `true`. |

### Parser

| Lean name | Contract |
|---|---|
| `Parser_clone_spec` | For any `C` whose `clone` returns an identical value, `Parser<C>::clone` returns an identical parser. Identical values are equal under the extensional `PartialEq` of the adapted specification. |

## Trusted boundaries

- Charon and Aeneas translate the release text faithfully.
- Aeneas standard-library models: fixed arrays (`Array α n`, `.val`), slices (`Slice α`),
  range indexing of arrays, `Vec` cloning, scalar arithmetic and casts, and array
  `Clone`/`PartialEq`. These match the Rust operations used: `[u8; 32]`, `[u16; 32]`,
  `&params[a..b]`, `usize` subtraction and `u8 as usize`.
- Shared references are modelled by values. `ParamsIter` holds a copy of the borrowed
  `Params`. This is sound because the borrowed value cannot change while the iterator
  lives.
- `Parser_clone_spec` is generic in `C`. It assumes only the stated property of the
  supplied `Clone` instance.

## Exclusions

- `Debug` for `Params`, `ParamsIter` (none derived), `State`, `Action`, `AsciiParser` and
  `Parser`. Formatter output is not modelled by Aeneas and is not a functional contract
  of the parser.
- `Params::iter` and `IntoIterator for &Params`. The release text calls `ParamsIter::new`,
  whose parameter `params` shadows the Lean namespace `params` and does not elaborate.
  They are specified on add-only copies in the adapted profile.
- `Copy` and `Eq` are marker traits with no body. `Eq` is covered by the `PartialEq`
  contracts.
- Provided methods of `Iterator` other than `next` and `size_hint` belong to `core`.
- `Utf8Parser` and its derives: the type wraps `utf8parse::Parser`, which is not
  extracted. Its contract is stated in the adapted specification.

## Suspected violations

The proof team will try to refute these with a checked theorem or a native reproducer.

- **V1 — `Params::len` counts values, not parameters.** Natural contract:
  `Params_len_counts_parameters` (`len` = number of groups, per "Returns the number of
  parameters"). For `ESC [ 1 : 2 m`, `csi_dispatch` receives a `Params` with one group
  `[1, 2]`. `iter` yields one item, but `len()` returns 2.
- **V2 — `ParamsIter::size_hint` overstates the remaining items.** Natural contract:
  `ParamsIter_size_hint_spec`. For the same input, `params.iter().size_hint()` is
  `(2, Some(2))`, while the iterator yields one item. `std` calls such an iterator buggy.
  It is not unsafe.
- **V3 — `PartialEq for Params` compares unobservable storage.** Natural contract:
  `Params_eq_spec`. The derived `eq` compares all 32 value and count slots and
  `current_subparams`. A parser that has handled `ESC [ 1 ; 2 ; 3 m` and then `ESC [ 4 m`
  passes a `Params` holding `[[4]]` with stale slots. A fresh parser given `ESC [ 4 m`
  passes a `Params` holding `[[4]]` with zero slots. Clones of the two compare unequal,
  although `len`, `iter` and `Debug` agree.

## Design log

1. **`len` ambiguity.** The method documentation says "Returns the number of
   parameters". `iter` documents "all parameters and subparameters" and yields one item
   per parameter. The private field documentation says "Total number of parameters and
   subparameters". The public method documentation governs, so the natural contract is
   the number of groups. Both readings are stated so that a proof or refutation settles
   which one the release meets.
2. **Equality.** A type whose only observations are `len`, `iter` and `Debug` should
   compare by those observations. Field-wise equality that includes stale storage beyond
   `len` is not acceptable as the public contract. The soundness direction is stated
   separately because it can hold even when the full contract fails.
3. **`size_hint`.** The contract is the `std` one, not "exact". `ParamsIter` does not
   implement `ExactSizeIterator`.
4. **Invariant, not reachability proofs.** Contracts quantify over all values satisfying
   `ParamsRepr`. The adapted profile's `Parser` contracts show that the crate only
   produces such values.
5. **Clone.** The contract is an identical copy. This is stronger than equality under
   `PartialEq`, and it is what the derived bodies should produce.
