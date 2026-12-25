# anstyle-parse 1.0.1 — public API inventory

Scope: default features (`utf8`), target `aarch64-apple-darwin`. Contract references point
to `aeneas/profiles/<profile>/specification.md` (prose) and
`aeneas/profiles/<profile>/proofs/Specs.lean` (Lean `def … : Prop`; namespace
`AnstyleParseSpec` for `default`, `AnstyleParseAdaptedSpec` for `adapted`).

Status after the 2026-12-15 Aeneas managed runs and the Creusot run (identifiers in each profile's `results.md` and `creusot/results.md`). Tool: Aeneas = `aeneas/profiles/*`, Creusot = `creusot/` (annotated copy of the release bodies with embedded utf8parse; see `creusot/correspondence.md`).
`proved (release)` is a theorem on the unchanged release body; `proved (adapted)` is a
theorem on an add-only adapted copy whose correspondence to the release rests on native
differential tests; `refuted` is a checked `¬ contract` theorem; `unproved` and
`excluded` give the reason. Suspected violations V1–V8 are described in the
specifications; findings are in `verification/findings/`.

The [release supplement](aeneas/release/README.md) uses the adapted profile's
frozen contracts with release entry points. Its theorem names have the prefix
`ReleaseProofs.`. These local checks are separate from the managed reports.

## Crate root

| Item | Rust signature | Contract | Profile | Tool | Status |
|---|---|---|---|---|---|
| `Parser` (struct) | `pub struct Parser<C = DefaultCharAccumulator>` | adapted §Abstract parser state (`Model`, `Abs`) | adapted | — | type; see the rows below |
| `Parser::new` | `impl<C: CharAccumulator> Parser<C> { pub fn new() -> Parser }` | adapted §Exclusions; intended: `Parser_default_spec` with `C = Utf8Parser`; V8; Creusot `NEW` | creusot | Creusot | proved (Creusot, annotated release body, partial correctness): `NEW` (`is_initial(result)`); API observation ANSTYLE-PARSE-006 (native) |
| `Parser::advance` | `pub fn advance<P: Perform>(&mut self, performer: &mut P, byte: u8)` | `Parser_advance_spec` (V6); `Parser_advance_spec_no_lead_completion` (variant); `Csi_sequence_spec`; `Osc_sequence_spec`; `Parser_ascii_advance_total` (V5) | adapted | Aeneas | proved (Aeneas adapted copy): one step under the no-lead-completion premise (`parser_advance_spec_no_lead_completion`), CSI and OSC sequences (`csi_sequence_spec`, `osc_sequence_spec`); refuted: `Parser_advance_spec` (005), `Parser_ascii_advance_total` (003); release UTF-8 helper proved (`utf8_step`), full release body blocked in Aeneas (`u8 as char`, MaybeUninit, raw pointer) and Creusot (raw-pointer dereference in `osc_dispatch`, transmute without contract; `creusot/probes/`) |
| `Default for Parser<C>` | `#[derive(Default)]`, `C: Default` | `Parser_default_spec`; Creusot `DEFAULT-GEN` | adapted, creusot | Aeneas + Creusot | proved: Aeneas adapted `parserDefault`; Creusot (annotated copy; derived impl verified as the `creusot-std` derive expansion, partial correctness) `DEFAULT-GEN`, `DEFAULT-U8` |
| `Clone for Parser<C>` | `#[derive(Clone)]`, `C: Clone` | `Parser_clone_spec` | default | Aeneas | proved (release): `parserClone` (premise: `C::clone` is the identity) |
| `PartialEq for Parser<C>` | `#[derive(PartialEq)]`, `C: PartialEq` | `Parser_eq_spec` (V4); `Parser_eq_sound` | adapted | Aeneas | refuted (adapted): `parserEq_refuted` (ANSTYLE-PARSE-002); soundness proved (adapted): `parserEqSound` |
| `Eq for Parser<C>` | `#[derive(Eq)]` | marker; covered by `Parser_eq_spec` | none | — | excluded: marker trait, no body |
| `Debug for Parser<C>` | `#[derive(Debug)]` | — | none | — | excluded: formatter output not modelled |
| `CharAccumulator` (trait) | `pub trait CharAccumulator: Default { fn add(&mut self, byte: u8) -> Option<char>; }` | adapted §Accumulators; instance predicate `Utf8Accumulator_spec`; generic premise of `Parser_advance_spec` | adapted | — | generic parameter of the advance theorems |
| `DefaultCharAccumulator` | `pub type DefaultCharAccumulator = Utf8Parser;` (with `utf8`) | adapted §Exclusions | none | — | type alias of `Utf8Parser` (no method); covered through the `Utf8Parser` rows |
| `AsciiParser` (struct) | `pub struct AsciiParser;` | — | — | — | — |
| `CharAccumulator for AsciiParser` | `fn add(&mut self, _byte: u8) -> Option<char>` | `AsciiParser_add_spec` (V5) | adapted | Aeneas | refuted (release body): `asciiParserAdd_refuted` (ANSTYLE-PARSE-003) |
| `Default for AsciiParser` | `#[derive(Default)]` | `AsciiParser_default_spec` | default | Aeneas | proved (release): `asciiParserDefault` |
| `Clone for AsciiParser` | `#[derive(Clone)]` | `AsciiParser_clone_spec` | default | Aeneas | proved (release): `asciiParserClone` |
| `PartialEq for AsciiParser` | `#[derive(PartialEq)]` | `AsciiParser_eq_spec` | default | Aeneas | proved (release): `asciiParserEq` |
| `Eq for AsciiParser` | `#[derive(Eq)]` | marker | none | — | excluded: marker trait, no body |
| `Debug for AsciiParser` | `#[derive(Debug)]` | — | none | — | excluded: formatter output not modelled |
| `Utf8Parser` (struct) | `pub struct Utf8Parser { utf8_parser: utf8parse::Parser }` | — | — | — | — |
| `CharAccumulator for Utf8Parser` | `fn add(&mut self, byte: u8) -> Option<char>` | `Utf8Accumulator_spec` (V7); Creusot `U8-ADD` | creusot | Creusot | proved (Creusot, annotated release body with embedded utf8parse, partial correctness): `U8-ADD` incl. trait refinement; describes the byte loss of ANSTYLE-PARSE-004; restart contract `U8-ADD-RESTART` violated (native, 004) |
| `Default for Utf8Parser` | `#[derive(Default)]` | Creusot `U8-DEFAULT` | creusot | Creusot | proved (Creusot): `U8-DEFAULT` |
| `Clone for Utf8Parser` | `#[derive(Clone)]` | Creusot `U8-CLONE` | creusot | Creusot | proved (Creusot): `U8-CLONE` |
| `PartialEq for Utf8Parser` | `#[derive(PartialEq)]` | Creusot `U8-EQ` | creusot | Creusot | proved (Creusot): `U8-EQ` |
| `Eq for Utf8Parser` | `#[derive(Eq)]` | marker | none | — | excluded: marker trait, no body |
| `Debug for Utf8Parser` | `#[derive(Debug)]` | — | none | — | excluded: formatter output not modelled |
| `Perform` (trait) | `pub trait Perform` | adapted §Performer calls (`Call`, `ActualCall`, `replay`) | adapted | — | generic parameter of the advance theorems |
| `Perform::print` (default) | `fn print(&mut self, _c: char) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |
| `Perform::execute` (default) | `fn execute(&mut self, _byte: u8) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |
| `Perform::hook` (default) | `fn hook(&mut self, _params: &Params, _intermediates: &[u8], _ignore: bool, _action: u8) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |
| `Perform::put` (default) | `fn put(&mut self, _byte: u8) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |
| `Perform::unhook` (default) | `fn unhook(&mut self) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |
| `Perform::osc_dispatch` (default) | `fn osc_dispatch(&mut self, _params: &[&[u8]], _bell_terminated: bool) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |
| `Perform::csi_dispatch` (default) | `fn csi_dispatch(&mut self, _params: &Params, _intermediates: &[u8], _ignore: bool, _action: u8) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |
| `Perform::esc_dispatch` (default) | `fn esc_dispatch(&mut self, _intermediates: &[u8], _ignore: bool, _byte: u8) {}` | `Perform_default_methods_spec` | adapted | Aeneas | proved (release trait body, adapted profile): `performDefaults` |

## `Params` and `ParamsIter` (re-exported from `params`)

| Item | Rust signature | Contract | Profile | Tool | Status |
|---|---|---|---|---|---|
| `Params` (struct) | `pub struct Params` (private fields) | default §Parameter groups (`ParamsRepr`, `ParamsOpen`) | default, adapted | — | type; see the rows below |
| `Params::len` | `pub fn len(&self) -> usize` | `Params_len_counts_parameters` (V1); alternative reading `Params_len_counts_values` | default | Aeneas | refuted (release): `paramsLen_refuted` (ANSTYLE-PARSE-001); actual behaviour `paramsLenCountsValues` (counts values) |
| `Params::is_empty` | `pub fn is_empty(&self) -> bool` | `Params_is_empty_spec` | default | Aeneas | proved (release): `paramsIsEmpty` |
| `Params::iter` | `pub fn iter(&self) -> ParamsIter<'_>` | `Params_iter_spec` | adapted, release supplement | Aeneas | proved (release and adapted): `paramsIter` |
| `IntoIterator for &Params` | `fn into_iter(self) -> ParamsIter<'a>` (`Item = &'a [u16]`) | `Params_into_iter_spec` | adapted, release supplement | Aeneas | proved (release and adapted): `paramsIntoIter` |
| `Default for Params` | `#[derive(Default)]` | `Params_default_spec` | default | Aeneas | proved (release): `paramsDefault` |
| `Clone for Params` | `#[derive(Clone)]` | `Params_clone_spec` | default | Aeneas | proved (release): `paramsClone` |
| `PartialEq for Params` | `#[derive(PartialEq)]` | `Params_eq_spec` (V3); `Params_eq_sound` | default | Aeneas | refuted (release): `paramsEq_refuted` (ANSTYLE-PARSE-002); proved (release): soundness `paramsEqSound` |
| `Eq for Params` | `#[derive(Eq)]` | marker | none | — | excluded: marker trait, no body |
| `Debug for Params` | `fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result` | — | none | — | excluded: formatter output not modelled |
| `ParamsIter` (struct) | `pub struct ParamsIter<'a>` (private fields) | default `IterAt` | default | — | type; see the rows below |
| `Iterator::next for ParamsIter` | `fn next(&mut self) -> Option<&'a [u16]>` | `ParamsIter_next_spec` | default | Aeneas | proved (release): `paramsNext` |
| `Iterator::size_hint for ParamsIter` | `fn size_hint(&self) -> (usize, Option<usize>)` | `ParamsIter_size_hint_spec` (V2) | default | Aeneas | refuted (release): `paramsSizeHint_refuted` (ANSTYLE-PARSE-001); actual behaviour `paramsSizeHint` |
| Other `Iterator` provided methods | `core` default methods | — | none | — | excluded: `core` code, not crate code |

## `state` module

| Item | Rust signature | Contract | Profile | Tool | Status |
|---|---|---|---|---|---|
| `state::state_change` | `pub const fn state_change(state: State, byte: u8) -> (State, Action)` | `StateChange_spec` (model `specTransition`) | adapted, release supplement | Aeneas | proved (release and adapted): `stateChange` (all 16 × 256 inputs), release `unpack_eq` and `nibble_tags` under a byte-to-enum model. Creusot lacks the transmute contract |
| `State` (enum) | `#[repr(u8)] pub enum State { Anywhere = 0, …, Utf8 = 15 }` | adapted §Discriminants (`stateOfNat`) | adapted | Aeneas | — |
| `TryFrom<u8> for State` | `fn try_from(raw: u8) -> Result<State, u8>` | `State_try_from_spec` | adapted, release supplement | Aeneas | proved (release and adapted): `stateTryFrom` |
| `Default for State` | `#[derive(Default)]` (`#[default] Ground`) | `State_default_spec` | default | Aeneas | proved (release): `stateDefault` |
| `Clone for State` | `#[derive(Clone)]` | `State_clone_spec` | default | Aeneas | proved (release): `stateClone` |
| `Copy for State` | `#[derive(Copy)]` | marker | none | — | excluded: marker trait, no body |
| `PartialEq for State` | `#[derive(PartialEq)]` | `State_eq_spec` | default | Aeneas | proved (release): `stateEq` |
| `Eq for State` | `#[derive(Eq)]` | marker | none | — | excluded: marker trait, no body |
| `Debug for State` | `#[derive(Debug)]` | — | none | — | excluded: formatter output not modelled |
| `Action` (enum) | `#[repr(u8)] pub enum Action { Nop = 0, …, BeginUtf8 = 15 }` | adapted §Discriminants (`actionOfNat`) | adapted | Aeneas | — |
| `TryFrom<u8> for Action` | `fn try_from(raw: u8) -> Result<Action, u8>` | `Action_try_from_spec` | adapted, release supplement | Aeneas | proved (release and adapted): `actionTryFrom` |
| `Default for Action` | `#[derive(Default)]` (`#[default] Nop`) | `Action_default_spec` | default | Aeneas | proved (release): `actionDefault` |
| `Clone for Action` | `#[derive(Clone)]` | `Action_clone_spec` | default | Aeneas | proved (release): `actionClone` |
| `Copy for Action` | `#[derive(Copy)]` | marker | none | — | excluded: marker trait, no body |
| `PartialEq for Action` | `#[derive(PartialEq)]` | `Action_eq_spec` | default | Aeneas | proved (release): `actionEq` |
| `Eq for Action` | `#[derive(Eq)]` | marker | none | — | excluded: marker trait, no body |
| `Debug for Action` | `#[derive(Debug)]` | — | none | — | excluded: formatter output not modelled |

## Not public

`ReadmeDoctests` exists only under `cfg(doctest)`. `Parser::{params, intermediates,
process_utf8, perform_state_change, osc_dispatch, perform_action}`,
`Params::{is_full, clear, push, extend}`, `ParamsIter::new`, `state::{unpack, pack,
table::STATE_CHANGES}`, `MAX_*` constants and `VtUtf8Receiver` are private. The release supplement
checks `process_utf8`, `state_change_` and `unpack` directly. Other helpers enter
the proofs through the public contracts above.
