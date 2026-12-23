# Release correspondence

The subject is the crates.io humantime 2.4.0 archive (SHA-256
`15cdd26707701c53297e2fa6afb323d55fbc1d0810c3aec078ae3ef0424c3c15`). It is restored in
`../.work/source` and checked file by file against [../source.lock.json](../source.lock.json)
before and after each run. Default features apply. Target: `aarch64-apple-darwin`.

## Release variant (`src/`): annotation-only

`src/lib.rs`, `src/wrapper.rs`, `src/date.rs` and `src/duration.rs` are the release files
with additions only. [scripts/verify.py](scripts/verify.py) (`check_annotations`)
removes the following and compares the remainder with the release bytes. The comparison
must be byte-identical, and it runs before staging and again after proving.

1. Whole-line blocks between `// creusot:begin` and `// creusot:end`. These hold only
   `#[cfg(creusot)]` items: creusot-std imports, `mod std_model`, the `View` and `DeepModel`
   impls for `humantime::Duration`, duration decomposition and safety lemmas, and a Creusot-only `Timestamp` stand-in (below).
2. Whole lines of the form `#[cfg_attr(creusot, …)]`. These are contracts (`requires`,
   `ensures`, `check(ghost)`), `creusot::no_translate`, the creusot-std `DeepModel` derive
   on the enums `DurationError`, `TimestampError` and `Precision`, and `cfg(any())` (below).

`src/std_model.rs` is new and compiled only under `cfg(creusot)`. It holds the trusted
standard-library contracts ledgered in [assumptions.md](assumptions.md). No function body
changes. A native build without `cfg(creusot)` compiles exactly the release items.

**Not translated.** `creusot::no_translate` keeps Creusot from translating a body. The
body is never trusted, called by a verified body, or claimed. It is applied to the
release parsers and their private helpers (`parse_duration`, `Parser::*`,
`Unit::from_str`, `parse_rfc3339`, `parse_rfc3339_weak`), `Duration::from_str`,
`Timestamp::from_str`, and the `Display::fmt` bodies of `DurationError`,
`TimestampError`, `FormattedDuration` and `humantime::Duration`, including
`item`/`item_plural`. Each uses a construct that the pinned Creusot rejects or cannot
specify (see [results.md](results.md)).

**Excluded from the Creusot build** by `#[cfg_attr(creusot, cfg(any()))]`:

- `Display for Rfc3339Timestamp`. Its nested `const BUF_INIT = *b"…"` is translated as a
  separate item even under `no_translate`, and the byte-string literal crashes Creusot.
- `Display for Timestamp`, which calls the previous impl.
- The release definition of `Timestamp` with its derives. Under `cfg(creusot)` the
  `// creusot:begin` block declares a stand-in `pub struct Timestamp(SystemTime)` with the
  same single field and only `#[derive(Clone, Copy)]`. The release derive of
  `PartialEq`/`PartialOrd` would need a creusot-std `DeepModel` for `std::time::SystemTime`.
  creusot-std does not provide one, and the orphan rule forbids adding one. So the
  derived comparison traits of `Timestamp` do not exist in the Creusot build and carry no
  claim. The verified `Timestamp` methods (`as_ref`, `deref`, both `From`s) are the
  release bodies, and they use only the field.

Without these exclusions the crate does not compile under Creusot.

## Adapted-derive variant (generated)

[scripts/adapt_derives.py](scripts/adapt_derives.py) generates this variant from `src/` by
a fixed list of exact replacements. Each `old` text must occur once. The changes:

| Release | Adapted-derive |
| --- | --- |
| `DurationError`: `#[derive(Debug, PartialEq, Clone)]` | `#[derive(Debug)]` and a `cfg(creusot)` derived `DeepModel`. Hand-written `PartialEq::eq` (variant-wise field comparison, `_ => false`) and `Clone::clone` (field-wise `Clone::clone`), the shape of the std derive expansion |
| `FormattedDuration`: `#[derive(Debug, Clone)]` | `#[derive(Debug)]` and hand-written `Clone` (`FormattedDuration(Clone::clone(&self.0))`) |
| `humantime::Duration`: `#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]` | `#[derive(Debug, Copy, Eq, Hash)]` and a `cfg(creusot)` `DeepModel` (the std duration's nanoseconds). Hand-written `Clone` (`*self`), `PartialEq` (`self.0 == other.0`), `PartialOrd`/`Ord` (delegating to the field), `Default` (`Duration(Default::default())`) |
| `Timestamp`: `#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]` | `Clone` removed from the derive list (and from the Creusot stand-in) and hand-written as `*self` |
| `Precision` (private): `#[derive(Debug, Clone, PartialEq, Eq)]` | hand-written `Clone` (variant-wise) |
| `Rfc3339Timestamp`: `#[derive(Debug, Clone)]` | hand-written `Clone` (field-wise) |

The std derive expansion uses `core::intrinsics::discriminant_value` for the enum
`PartialEq`. That is an unstable intrinsic, so the hand-written impl uses an exhaustive
tuple match with the same result. Everything else is unchanged, including the `Debug`, `Eq`
and `Hash` derives and all function bodies.

Equivalence of the adapted impls with the release derives is **not proved**. The evidence
is [scripts/native-comparison.sh](scripts/native-comparison.sh), which the runner calls. It
builds the unmodified archive and the generated adapted tree with Rust 1.94.1 in debug and
optimized builds. It then compares `==`/`!=`, `clone`, `partial_cmp`, `cmp`, the
comparison operators, `default`, `Debug` text, `get_ref` and `Display` text on finite
samples ([native/comparison.rs](native/comparison.rs)).

## What correspondence does not cover

The verified contracts are about the translated bodies under Creusot's semantics and the
trusted std contracts. The annotation check shows that the release-variant bodies are the
release bodies. It does not show that Creusot's translation is faithful.
