# Creusot results for anstyle-parse 1.0.1

## Local verification on 2026-12-23

Creusot 0.14.0 and Why3find with caching disabled closed **243 of 243 expected root
goals** in **89 target modules** on `aarch64-apple-darwin` with the default features.
The audit matched the generated goals to the expected inventory, proof trees and Why3
sessions. Input and tool fingerprints stayed unchanged. Both archive correspondence
checks passed. The 52 excluded modules contain 100 enumerated roots plus one module
Why3 could not parse.

The run used `.work/tools/heavy.sh python3.11 scripts/verify.py` with local Why3
socket access. The ignored wrapper serializes commands with a file lock. The runner
staged an isolated workspace outside the repository. See `.work/runs/run-ler_8sb_/` for
`proof.log`, `native-tests.log`, `verif/`, `workspace-inputs/` and `result.json`
(SHA-256 `b168404850beeb2e6af45b1ee24e575cd8882e53535a82cb3aa1c838c1851a0f`).
This rechecks the local profile after the publication generator gained a verification-only
doctest guard. The earlier `run-6yhkpcg9` had the same proof targets. The separate
[publication package](publication/README.md) now passes its derivation check and the
same 89 selected modules passed an independent local solver run. The receipt above
covers the verification profile only.

## Supplementary coverage of unchanged bodies

The following checks use the release executable text with annotation-only additions.
They supplement the frozen scope and reuse the adapted Aeneas contracts for the
conversions and iterator constructors. They do not assume that the adapted Aeneas
functions are equivalent to the release.

| Item | Checked guarantee | Premises and limits |
| --- | --- | --- |
| `State::try_from`, `Action::try_from` | Each byte 0 through 15 yields the named variant in discriminant order. All other bytes yield `Err(raw)`. | No input restriction. The contracts list the variants separately from the arrays. Both array definitions are checked. |
| `Params::iter`, `IntoIterator for &Params`, `ParamsIter::new` | The iterator references an equal `Params` and starts at index zero. | No input restriction. The existing iterator laws also closed. They express index monotonicity and the end condition only. |
| `Params::{len,is_empty,is_full}` | Return the stored length, whether it is zero and whether it is 32, respectively. | This length counts slots including subparameters. It need not count iterator items. |
| `Params::clear` | Both counters reset and both arrays remain unchanged. | No input restriction. |
| `Params::{push,extend}` | Write the item and group length, preserve all other slots and increment the stored length. `push` resets the open count and `extend` increases it by one. | Open count ≤ stored length < 32. These are storage updates, with no claim of complete parameter parsing. |
| `Parser::params` | Returns the stored parameters. | No input restriction. |
| `Parser::process_utf8` | Relates the accumulator update to `C::add`. For `None`, performer and state stay unchanged. For `Some(c)`, the performer satisfies the `P::print(c)` relation and state becomes `Ground`. Other parser fields are preserved. | Generic callback postconditions as in specification section 5. This describes effects on return and does not count observable calls. |
| `utf8parse::Parser::new` | Ground state, zero point, empty pending bytes and valid decoder invariant. | Embedded utf8parse 0.2.2 dependency. |

The checked consumer `parser_spec/stale_params_after_clear` runs `Params::default()`,
`push(1)` and `clear()`. It establishes the two zero counters and every array slot of
the `pStale` value in the default Aeneas profile (`Proofs/Params.lean`). Both slot-zero
values are 1 and all other slots are 0. This is a construction using internal parameter
operations. It does not prove reachability from parser input bytes or establish an
equivalence theorem between the two proof systems.

## Targets

| Id | Item | Status | Where |
| --- | --- | --- | --- |
| `U8P-STEP` | `utf8parse::Parser::advance` (+ `perform_action`, `types::State::advance`) | proved (partial correctness) | `utf8parse/impl_Parser/{advance,perform_action}`, `utf8parse/types/impl_State/advance` |
| `L-DECODE-SCALAR` | well-formed ⇒ scalar in its code-point row | proved | `utf8_spec/lemma_decode_scalar` |
| `L-ENC-INJ` | encoding injective on proper prefixes (via `dec(enc(s)) == s`) | proved | `utf8parse/model/lemma_enc_inj`, `lemma_dec_enc{,1,2,3}` |
| step lemma | one utf8parse step = Table 3-7 accumulator step | proved | `utf8parse/model/lemma_step` |
| `U8-ADD` | `<Utf8Parser as CharAccumulator>::add` and its trait refinement | proved (partial correctness) | `impl_CharAccumulator_for_Utf8Parser/{add,add__refines}` |
| receiver contracts | `VtUtf8Receiver::{codepoint, invalid_sequence}` | proved | `impl_Receiver_for_VtUtf8Receiver/*` |
| `U8P-DEFAULT`, `U8P-CLONE` | derived `Default`, `Clone` of `utf8parse::Parser` | proved | derived impls + `utf8parse/model/{u8p_default,u8p_clone}` |
| `U8P-EQ` | derived `PartialEq` of `utf8parse::Parser` | proved, restated (see below) | `utf8parse/impl_PartialEq_for_Parser/*`, `utf8parse/model/u8p_eq` |
| `U8-DEFAULT`, `U8-CLONE`, `U8-EQ` | derived impls of `Utf8Parser` (with trait refinements) | proved | `impl_{Default,Clone,PartialEq}_for_Utf8Parser/*`, `parser_spec/u8_{default,clone,eq}` |
| `NEW` | `Parser::new` ensures `is_initial(result)` | proved (partial correctness) | `impl_Parser_C/new` |
| `DEFAULT-U8` | `Parser::<Utf8Parser>::default()` has `is_initial` | proved | `parser_spec/default_u8` |
| `DEFAULT-GEN` | `Parser::<C>::default()`: `parser_inv`, `is_initial_fields`, `exists c0` with `C::default` postcondition and `model == init_model(c0)` | proved | `parser_spec/default_gen`, `impl_Default_for_Parser_C/*` |
| `U8-ADD-RESTART` | restart on an interrupting lead byte | **refuted** by the checked trace `default(); add(0xC2); add(0xC3)`. The second call returns U+FFFD and leaves no pending byte (004). | `parser_spec/u8_add_restart_refuted` |
| `L-TABLE-COMPLETE` | Table 3-7 transcription completeness | **open** (not stated in this round) | — |
| `SC`, `SC-LOOKUP`, `UNPACK` | `state_change`, `state_change_`, `unpack` | **blocked** | excluded |
| `ADV-NAT`, `ADV-NLC`, `ADV-U8` | `Parser::advance` | **blocked** | excluded |

Auxiliary obligations also closed: derived `Default`/`Clone`/`PartialEq`/`Eq` of
`utf8parse::types::State`, `Default` of `Params` and of the anstyle `State`, the model and
invariant definitions (`model`, `parser_inv`, `params_inv`, `wf_from`, `groups_from`, views,
deep models) and the `byte` helper.

### Restatements and limits

* `U8P-INV` is not a Creusot type invariant of `utf8parse::Parser` (its `perform_action`
  takes `&mut self` between the point update and the state update, where the invariant does
  not hold). `U8P-STEP` states it as explicit `requires`/`ensures`. `Utf8Parser` carries it
  as its type invariant, so `U8-ADD` keeps the specified form and refines the trait.
* `U8P-EQ`: the deep model of `utf8parse::Parser` is the pending view on values satisfying
  `U8P-INV` and an injective length encoding of the fields otherwise. The derived `eq`
  refines the trait contract for all values; `result == (self@ == rhs@)` is proved for
  values satisfying `U8P-INV` (`u8p_eq`). `U8-EQ` has the specified form.
* `NEW` is proved as `is_initial(result)`. The "hence `PINV-U8` and `model == init_model`"
  consequences are not separately stated for `NEW`; `DEFAULT-GEN` states `parser_inv` and
  the model equation for the generic default.
* Termination: only `types::State::advance` (and the `from_u32_unchecked` model) carry
  `#[check(terminates)]`. The other targets are partial-correctness results; they are
  loop-free and non-recursive, but call generic receiver methods or derived impls that are
  not declared terminating.

### Review notes (2026-12-15, independent review; recorded after the run)

* The derive contracts `U8-DEFAULT`, `U8-CLONE`, `U8-EQ`, `U8P-DEFAULT`, `U8P-CLONE`,
  `U8P-EQ`, `DEFAULT-U8` and `DEFAULT-GEN` are proved as checked consumer functions
  (`parser_spec::u8_*`, `parser_spec::default_u8`, `parser_spec::default_gen`,
  `utf8parse::model::u8p_*`) that call the derived impls and assert the specified
  postcondition. The impls themselves carry only the field-wise contracts of the
  `creusot-std` derives, so a Creusot caller of `Utf8Parser::default()` sees the field-wise
  contract. The derived bodies verified are the `creusot-std` derive expansions, not the
  `core` derive expansions of the release build.
* The array `Default` extern specs in `src/std_model.rs` have no `requires`; for an element
  type whose `default` has a precondition they would be stronger than `std`. Only `u8`,
  `u16` and `(usize, usize)` (no preconditions) are used, so this does not affect the
  results; it should be tightened before reuse.
* Documentation nits not changed in this run (they are fingerprinted inputs): the comment
  on `DeepModel for Parser<C>` in `src/parser_spec.rs` refers to the release `PartialEq`
  derive, which is omitted under `cfg(creusot)`; `correspondence.md` change 1 calls the
  embedded utf8parse inner attributes inert although `#![deny(clippy::…)]` still applies;
  `README.md` shows a placeholder path for `heavy.sh`.

## Blocked and excluded

* `state_change` / `unpack` (`SC`, `UNPACK`): `mem::transmute::<u8, State>` and
  `::<u8, Action>` have no contract ("calling external function `transmute` with no
  contract will yield an impossible precondition", `probes/unsafe-boundaries/p.log`). No
  model was added.
* `Parser::advance` and its helpers (`ADV-*`): `osc_dispatch` dereferences a raw pointer,
  which Creusot rejects (`probes/unsafe-boundaries/p.log`). It is marked
  `creusot::no_translate` under `cfg(creusot)`, carries no contract and is not trusted for
  anything; `perform_action`, `perform_state_change` and `advance` are excluded, and also
  reach `state_change`. Creusot 0.14 additionally emits Coma for `impl_Parser_C/perform_action`
  that Why3 cannot parse (recorded by the runner as an inventory error of an excluded module).
* `SC-LOOKUP` is blocked separately. In `state/state_change_0.coma` the discriminant
  temporary `_5` is an arbitrary byte. The cast to `state_idx` lacks a relation to
  `state`, so even the 16-row index bound is unavailable.
* Creusot reports missing contracts for range indexing in `Parser::intermediates` and
  `ParamsIter::next`. The latter already has an Aeneas proof. The Creusot profile
  excludes iterator advancement, `size_hint`, formatting, `PartialEq for Parser<C>`
  (omitted under `cfg(creusot)`, see correspondence change 2), `Clone for Parser<C>`,
  `AsciiParser`, remaining derives and default performer methods.
  See [targets.json](targets.json) for the exact exclusions.

## Assumptions and source changes

Standard-library contracts: `core::char::from_u32_unchecked` (requires a scalar value,
ensures `result@ == i@`) and element-wise `Default` for `[T; 2]`, `[T; 16]`, `[T; 32]`
([assumptions.md](assumptions.md)). Source changes, all disclosed in
[correspondence.md](correspondence.md) and checked by `scripts/check-correspondence.py`:
utf8parse embedded as a module (dependency path); `cfg(creusot)`-only derive replacement for
`Parser<C>` (drops `PartialEq`/`Eq`); `creusot-std` derive selection under `cfg(creusot)`;
`no_translate` on `osc_dispatch`; `pub(crate)` field re-declarations under `cfg(creusot)` for
`utf8parse::Parser` and `Params`; plus enumerated contract and ghost additions. Native
builds compile the release declarations.

## Native evidence (separate from proof)

`scripts/native-comparisons.sh` builds the release crate with the registry utf8parse 0.2.2
and the annotated copy with Rust 1.94.1 and compares `Utf8Parser::add` (output, Debug state,
clone, equality) on every 1- and 2-byte input and every 3-byte input with a lead first byte,
and `Parser::advance` events and Debug state on every 1- and 2-byte input, plus twelve longer
inputs (valid and invalid UTF-8, CSI/OSC/DCS sequences, parameter and OSC overflow). The two enum
conversions are also checked against their expected numeric results on all 256 bytes
in both crates. Debug and optimized builds each passed 3,474,456 input comparisons. Finite agreement is not a proof of equivalence.

## Remaining work

Table 3-7 transcription completeness (`L-TABLE-COMPLETE`), the state-table lookup,
unpacking, full parser advancement and general termination remain open. The restart
contract has a counterexample, so a proof of that contract for the release is impossible.
