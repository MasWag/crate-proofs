# Release correspondence

The annotated copy in `src/` is built from two checksum-pinned archives:

| Annotated file | Release file | Archive |
| --- | --- | --- |
| `lib.rs`, `params.rs`, `state/{mod,definitions,table,codegen}.rs` | `src/...` of anstyle-parse 1.0.1 | `../.work/cache/a0571a23….crate` (pinned by `../source.lock.json`) |
| `utf8parse/mod.rs` | `src/lib.rs` of utf8parse 0.2.2 | registry `utf8parse-0.2.2.crate`, SHA-256 `06abde36…0821` (the checksum in the release `Cargo.lock`) |
| `utf8parse/types.rs` | `src/types.rs` of utf8parse 0.2.2 | same |

Files that exist only in the annotated copy contain no runtime code: `utf8_spec.rs` (Table 3-7
model and `L-DECODE-SCALAR`), `utf8parse/model.rs` (utf8parse view, encoding, `L-ENC-INJ`, step
lemma, and verification-only consumer functions), `parser_spec.rs` (models, invariants and
verification-only consumer functions, and the `U8-ADD-RESTART` negative witness
`u8_add_restart_refuted`), `std_model.rs` (standard-library contracts, see
[assumptions.md](assumptions.md)). Every program function in `utf8parse/model.rs` and
`parser_spec.rs` is `#[cfg(creusot)]`.

[`scripts/check-correspondence.py`](scripts/check-correspondence.py) reads both archives,
checks their SHA-256, removes exactly the marked additions (`// @creusot` lines and
`// @creusot-begin` … `// @creusot-end` blocks), restores the one marked replacement, and
requires every mapped file to equal the release bytes. It also checks the per-file number of
markers and the set of files. The runner executes it on the staged copy before and after the
proof.

## Source changes

### 1. utf8parse path (disclosed source change)

The release depends on the registry crate `utf8parse` (`use utf8parse as utf8;`). The
annotated copy has no such dependency. It declares `mod utf8parse;` (an added line), so the
unchanged `use utf8parse as utf8;` resolves to the embedded module `src/utf8parse/`. The
manifest replaces `utf8 = ["dep:utf8parse"]` by `utf8 = []`. The embedded files keep the
utf8parse crate-level inner attributes (`#![deny(...)]`, `#![cfg_attr(...)]`, `#![no_std]`);
inside a module the lint attributes still apply and `no_std` triggers a warning. The utf8parse `benches`
module stays `cfg(all(feature = "nightly", test))` and is not built.

### 2. Derive replacement for `Parser<C>` (disclosed, no native effect)

```text
#[cfg_attr(not(creusot), derive(Default, Clone, Debug, PartialEq, Eq))] // @creusot-replaces #[derive(Default, Clone, Debug, PartialEq, Eq)]
#[cfg_attr(creusot, derive(Default, Clone, Debug))] // @creusot
```

Without `cfg(creusot)` the expansion is the release derive. Under Creusot, the derived
`PartialEq`/`Eq for Parser<C>` are omitted: `core`'s derived `eq` compares the generic field
`utf8_parser: C`, which Creusot 0.14 accepts only with `C: DeepModel`, and the `creusot-std`
`PartialEq` derive would add that bound and break the release `Eq` derive. `PartialEq for
Parser<C>` is out of scope (specification section 1); nothing uses it in this round.

### 3. Derive macro selection (annotation, `cfg(creusot)` only)

`#[cfg(creusot)] use creusot_std::std::{clone::Clone, cmp::PartialEq, default::Default};`
(in `lib.rs` and `utf8parse/{mod,types}.rs`) and `default::Default` (in `params.rs`,
`state/definitions.rs`) make the
unchanged `#[derive(...)]` lists expand to the `creusot-std` derives, which attach
postconditions. Their bodies are field-wise: `Default` calls `Default::default()` per field
(the default variant for enums), `Clone` calls `Clone::clone` per field (a `match` for the
`Copy` enum `utf8parse::types::State`, where `core` expands to `*self`), `PartialEq` compares
fields with `==`. These differ syntactically from `core`'s expansions but compute the same
values; the native comparison exercises `Default`, `Clone` and `==` of `Utf8Parser` on every
tested state. Native builds use `core`'s derives.

### 4. `osc_dispatch` exclusion marker

`#[cfg_attr(creusot, creusot::no_translate)]` on the private `Parser::osc_dispatch`. Creusot
then does not translate its body and attaches no contract. It is not trusted for any claim;
`perform_action`, `perform_state_change` and `Parser::advance` are excluded (see
[results.md](results.md)). Native builds are unaffected.

### 5. Crate-visible fields under Creusot (`cfg`-gated, no native effect)

The fields of `utf8parse::Parser` (`point`, `state`) and of `Params` (`subparams`, `params`,
`current_subparams`, `len`) each get an added `#[cfg(not(creusot))]` line, and an added
`cfg(creusot)` block re-declares them in the same order as `pub(crate)`. Native builds keep
the release declarations. Reason: Creusot 0.14 treats a struct with private fields as opaque
outside its module, so the field-wise postconditions of the `creusot-std` `Default` and
`Clone` derives became unbound (`ERROR_UNBOUND_*` in the generated Coma) when used by
`Utf8Parser`, `Parser::new` and the derived `Default for Parser<C>`. `pub(crate)` stays
invisible outside the crate; `utf8parse` is a private module and `Params`'s fields remain
inaccessible to users.

## Annotation-only additions

All other additions are contracts, ghost statements and model items:

* `lib.rs`: imports and module declarations (block); `#[ensures(is_initial(result))]` on
  `Parser::new`; `derive(DeepModel)` on `AsciiParser`; the `U8-ADD` postconditions on
  `Utf8Parser::add`; postconditions on `VtUtf8Receiver::codepoint` and `invalid_sequence`
  (they write `Some(c)` / `Some(U+FFFD)` through the inner borrow and keep its prophecy).
* `params.rs`: imports; an identity `DeepModel` for `Params` (needed only so the release
  `PartialEq` derive translates; no `Params` equality contract is claimed); logic functions
  `wf_from`, `groups_from`, `open_len`, `params_inv`, `is_initial`; a placeholder
  `IteratorSpec` for `ParamsIter` (monotone index only; `ParamsIter::next` is not claimed).
* `state/definitions.rs`: imports; `derive(DeepModel)` on `State` and `Action`.
* `utf8parse/mod.rs`: imports and `mod model;` (block); the `U8P-STEP` contract on
  `Parser::advance`; in its body, a `snapshot!` of the entry value, a `proof_assert!` that
  instantiates `lemma_step` after `State::advance`, and a final `proof_assert!` that
  instantiates `lemma_view`; the contract of `perform_action` (`bitwise_proof` mode); in the
  `SetByte1`, `SetByte2` and `SetByte3` arms, six `proof_assert!` lines each that state the
  intermediate bit facts (alignment of `point` through `(point >> k) << k`, the value of the
  masked and shifted byte, and `point | x == point + x`).
* `utf8parse/types.rs`: imports; `derive(DeepModel)` on `State`; `#[check(terminates)]` and
  a postcondition on `State::advance` (a transcription `trans` of its own table, which the
  `advance` proof checks against Table 3-7 through `lemma_step`).

### Supplementary contracts for unchanged bodies

* `state/definitions.rs` adds 17 postconditions to each `try_from`. Each valid byte
  names its variant independently of the lookup array. All higher bytes return themselves
  in `Err`. The verification-only macro recursion limit in `lib.rs` accommodates the stack
  of attributes. The mapping follows the adapted Aeneas specification.
* `params.rs` adds contracts to `Params::{iter,len,is_empty,is_full,clear,push,extend}`,
  `ParamsIter::new` and `IntoIterator for &Params`. The constructors preserve the input
  and set the index to zero. The remaining contracts describe physical storage including
  unchanged slots. They do not equate slot counts with parameter-group counts.
* `parser_spec.rs` adds a verification-only consumer that constructs `Params::default()`,
  calls `push(1)` then `clear()`, and checks both empty counters and stale storage.
* `lib.rs` specifies `Parser::params` and the `process_utf8` helper. The latter uses
  the accumulator and performer postconditions from section 5 of the frozen specification.
* `utf8parse/mod.rs` adds the initial-state and empty-view conditions of `U8P-DEFAULT`
  to the dependency's own `Parser::new`.

Ghost statements (`snapshot!`, `proof_assert!`) are erased in native builds.

## Equivalence boundaries

* Specification-to-specification equivalence with the Aeneas profiles is a review argument
  (specification section 7), not a checked theorem.
* Equivalence of the annotated copy to the release is established by the byte-level strip
  check for unchanged runtime text, plus the five disclosed changes above. The native
  comparison (finite inputs, debug and optimized builds) is supporting evidence for changes 1
  and 3, not a proof.
