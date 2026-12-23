# anstyle-parse 1.0.1 — `adapted` profile specification

This profile targets the parser state machine. The Lean statements are in
`proofs/Specs.lean` (namespace `AnstyleParseAdaptedSpec`). Each contract is a
`def … : Prop`. Nothing in this file claims a proof. Contracts on unchanged release
bodies that translate directly (`Params::len`, `ParamsIter::next`, derives) are in the
`default` profile (`../default/specification.md`). Suspected violations V1–V3 are listed
there.

## Scope

- Source: crates.io `anstyle-parse` 1.0.1 (`.work/source`, pinned by
  `source.lock.json`), plus add-only verification copies (`.work/adapted`, patch
  `patches/adapted-additions.patch`, rationale `adapted-source.json`). No release line is
  changed.
- Features: default features only (`utf8`). The `core` feature is off, so `osc_raw` is an
  unbounded `alloc::vec::Vec<u8>` and the `MAX_OSC_RAW` check does not exist.
- Target: `aarch64-apple-darwin`.
- Generated model: `proofs/Generated/aarch64-apple-darwin/AnstyleParseAdapted.lean`.

### Functions and their release counterparts

| Generated function | Release item | Form |
|---|---|---|
| `Parser.advance_adapted` (+ `perform_state_change_adapted`, `perform_action_adapted`, `osc_dispatch_adapted`, `osc_slice_adapted`) | `Parser::advance` and its private helpers | adapted copy |
| `Parser.process_utf8` | `Parser::process_utf8` | release |
| `Parser.default_adapted` | derived `Default for Parser<C>` | adapted copy |
| `Parser.eq_adapted` (+ `osc_params_eq_adapted`) | derived `PartialEq for Parser<C>` | adapted copy |
| `state.state_change_adapted` (+ `state_change_lookup_adapted`, `unpack_adapted`) | `state::state_change` | adapted copy |
| `state.definitions.state_try_from_adapted`, `action_try_from_adapted` | `TryFrom<u8> for State`, `for Action` | adapted copy |
| `params.Params.iter_adapted`, `params_into_iter_adapted` | `Params::iter`, `IntoIterator for &Params` | adapted copy |
| `AsciiParser.Insts.Anstyle_parseCharAccumulator.add` | `CharAccumulator for AsciiParser` | release |
| `params.Params.{push, extend, clear, is_full}` | private `Params` methods | release |
| `Perform.*.default` | `Perform` default methods | release |
| `state.table.STATE_CHANGES` | generated table `src/state/table.rs` | release |

The adapted copies differ from the release bodies as follows:

- `byte as char` in the `Print` action is routed through the trait `ByteCharAdapted`. In
  Lean it is a structure with `byte_char : U8 → Result Char`. The release cast is the
  instance `CastByteChar`.
- `unpack` indexes the `STATES`/`ACTIONS` arrays instead of using `transmute`.
- `TryFrom<u8>` uses an explicit bounds check instead of `get().ok_or().copied()`.
- `osc_dispatch` builds the `[&[u8]; 16]` array in one expression instead of through
  `MaybeUninit` and a raw-pointer cast.
- `u16::saturating_mul(10)` is written as an explicit comparison with `u16::MAX / 10`.
- `osc_raw.clear()` is written as assignment of `Vec::new()`.
- The derived `Default` and `PartialEq` for `Parser` are written out field by field. The
  `[(usize, usize); 16]` field is compared element by element.
- Local variables named `state` and `params` are renamed, because Aeneas emits them
  inside Lean namespaces of the same name.

Equivalence of each copy to its release body is checked by native differential tests
only (`adapted_differential`). It is not proved. This is a release-correspondence gap and
is tracked separately from the contracts below.

## Observables and models

### State table

`specTransition : State → u8 → State × Action` is written from the
`generate_state_changes!` input in `src/state/codegen.rs`, not from `table.rs`.
`macroRow s` lists the macro lines of state `s` as byte ranges, in source order.
`rowLookup s b` returns the last matching line. The macro expands to assignments in
source order, so later lines win. The input has no overlapping ranges. `Utf8` has no row.

`specTransition s b` consults the `Anywhere` row first. If it has an entry for `b`, that
entry is the result. Otherwise the entry of `s` is the result. An unspecified entry is
`(Anywhere, Nop)`. A returned `Anywhere` state means "run the action and stay in the
current state". These rules follow the code and the documentation of `state_change`
("When `State::Anywhere` is returned, revert back to the prior state"). The function is
total over all 16 states, including `Anywhere` and `Utf8`, and all 256 bytes.

### Discriminants

`stateOfNat` and `actionOfNat` give the documented discriminants: `Anywhere = 0` …
`Utf8 = 15`, and `Nop = 0` … `BeginUtf8 = 15`.

### Parameter groups

The `ParamsRepr`, `ParamsOpen` and `IterAt` definitions are the same as in the default
profile.

### Abstract parser state

`Model C` has these fields:

| Field | Meaning |
|---|---|
| `state` | Current state. It is never `Anywhere`. |
| `intermediates` | Collected intermediate and private-marker bytes. At most 2. |
| `ignoring` | The ignore flag passed to `hook`, `csi_dispatch` and `esc_dispatch`. |
| `groups`, `openLen` | Stored parameter groups. The last group is open for subparameters when `openLen ≠ 0`, and then it has `openLen` values. |
| `param` | Decimal accumulator for the parameter being read. |
| `oscFields`, `oscCur` | Completed OSC fields (at most 16) and the bytes of the current field. |
| `utf8` | The character accumulator value of type `C`. |

`Abs p m` is the abstraction relation and representation invariant on the generated
`Parser C`:

- `p.state = m.state` and the state is not `Anywhere`;
- `intermediate_idx = |intermediates| ≤ 2`, and the first `intermediate_idx` slots hold
  them;
- `ParamsOpen p.params m.groups m.openLen`;
- `p.param = m.param`;
- OSC storage: `osc_num_params = |oscFields| ≤ 16`; `osc_raw` is the concatenation of
  the fields followed by `oscCur`; for `i < osc_num_params`, `osc_params[i]` holds the
  start and end offsets of field `i`. `;` separators are not stored;
- `p.ignoring = m.ignoring` and `p.utf8_parser = m.utf8`.

Stale slots beyond the stored lengths are unconstrained. `initModel c0` is the initial
state: `Ground`, everything empty, `ignoring = false`, `param = 0` and accumulator `c0`.

### Performer calls

`Call` lists the specified performer calls. Bytes and values are natural numbers.

- `print c`, `execute b`, `put b`, `unhook`;
- `hook groups intermediates ignore b` and `csiDispatch groups intermediates ignore b`;
- `oscDispatch fields bellTerminated`;
- `escDispatch intermediates ignore b`.

`ActualCall` is the same list with the generated argument types: `Params`, `&[u8]` and
`&[&[u8]]`. An actual call *matches* a specified call when the method is the same, the
scalar arguments are equal, the `Params` argument satisfies `ParamsRepr` for the
specified groups, and the slices hold the specified bytes. `replay perf x acts` runs the
actual calls in order on the `Perform` instance. A failing or diverging call stops the
replay.

### One-byte step

`specPure m b o` returns the specified calls and the next model for byte `b`. Here `o` is
the accumulator's result for this step (`none` when the step does not call the
accumulator). `needsAdd m b` holds in state `Utf8` and when the transition action is
`BeginUtf8`.

1. In state `Utf8`, the byte goes to `C::add`. If it returns `Some(c)`, the step prints
   `c` and the next state is `Ground`. Otherwise the state stays `Utf8`. The `Anywhere`
   row is not consulted. UTF-8 is handled out of band, as the crate documents.
2. Otherwise, let `(next, action) = specTransition state b`.
   - If `next = Anywhere`, only `action` runs and the state is unchanged.
   - Otherwise, three actions run in this order, as on vt100.net: the exit action of the
     old state, `action`, and the entry action of `next`. Then the state becomes `next`.
     There is one exception. If `action = BeginUtf8` and the accumulator returned a
     character, the state becomes `Ground` (design log item 4).
3. Exit actions: `DcsPassthrough` runs `unhook`. `OscString` runs `osc_end`.
4. Entry actions: `Escape`, `CsiEntry` and `DcsEntry` run `clear`. `DcsPassthrough` runs
   `hook`. `OscString` runs `osc_start`.

Actions:

| Action | Calls | Model change |
|---|---|---|
| `Nop`, `Ignore` | none | none |
| `Print` | `print(b as char)` | none |
| `Execute` | `execute(b)` | none |
| `Put` | `put(b)` | none |
| `Unhook` | `unhook()` | none |
| `Clear` | none | intermediates, groups and the open group are emptied; `param = 0`; `ignoring = false` |
| `Collect` | none | if 2 intermediates are stored, `ignoring = true`; otherwise append `b` |
| `Param` | none | if 32 values are stored, `ignoring = true`. Otherwise: `;` stores `param` and closes its group; `:` stores `param` and keeps the group open; a digit `d` sets `param = min(65535, 10·param + d)`. After `;` or `:`, `param = 0`. |
| `Hook`, `CsiDispatch` | `hook` / `csi_dispatch` with the updated groups, intermediates and ignore flag, and final byte `b` | if 32 values are stored, `ignoring = true`; otherwise store `param` and close its group |
| `EscDispatch` | `esc_dispatch(intermediates, ignoring, b)` | none |
| `OscStart` | none | OSC fields and current field emptied |
| `OscPut` | none | `;`: if fewer than 16 fields are complete, complete the current one; otherwise drop the `;`. Any other byte is appended to the current field. |
| `OscEnd` | `osc_dispatch(fields, b == 0x07)` | if fewer than 16 fields are complete, complete the current one first |
| `BeginUtf8` | `print(c)` if `C::add(b)` returns `Some(c)` | accumulator updated |

`MAX_PARAMS = 32` counts parameters and subparameters together. `MAX_INTERMEDIATES = 2`
and `MAX_OSC_PARAMS = 16`.

### Generic step contract

The accumulator `C` and the performer `P` are arbitrary Lean `CharAccumulator` and
`Perform` instances. `StepRealizes` states that there is a function `F` from accumulator
outcomes to (actual calls, new parser) such that:

- for every outcome `o` that `addStep` can return, `F o` has calls matching
  `specPure m b o` and a parser `p'` with `Abs p' (specPure m b o).2`;
- the generated function equals: run `addStep` (call `C::add` if `needsAdd`), then
  `replay` the calls of `F o`, then return `p'` with the final performer.

Failures and divergence of `C::add` and of any performer method therefore propagate
exactly. The accumulator is always called before any performer method in a step.

## Contracts

### State table and conversions

| Lean name | Contract |
|---|---|
| `StateChange_spec` | For every state `s` (all 16) and byte `b`, `state_change(s, b)` returns `specTransition s b`. |
| `State_try_from_spec` | `State::try_from(raw)` is `Ok` with the documented variant for `raw ≤ 15`, else `Err(raw)`. |
| `Action_try_from_spec` | Same for `Action`. |

### Params iteration

| Lean name | Contract |
|---|---|
| `Params_iter_spec` | For `ParamsRepr p gs`, `iter()` returns an iterator over `p` positioned before group 0. With `ParamsIter_next_spec` (default profile), iteration yields exactly `gs`. |
| `Params_into_iter_spec` | `(&p).into_iter()` returns the same as `iter()`. |

### Accumulators

| Lean name | Contract |
|---|---|
| `AsciiParser_add_spec` | `AsciiParser::add(b)` returns for every byte. A returned character is `b` itself (only for `b < 0x80`) or U+FFFD. Suspected violation V5. |
| `Utf8Accumulator_spec acc` | Predicate on a `CharAccumulator` instance. Starting from `C::default()`, the characters returned for any byte stream are the Unicode decoding of the stream with U+FFFD substituted for each maximal subpart (`utf8StreamDecode`). This is the intended contract of `Utf8Parser`. It has no generated target, because `utf8parse` is not extracted. Suspected violation V7. |

The UTF-8 model follows the Unicode Standard, chapter 3: Table 3-7 for well-formed
sequences, and "U+FFFD substitution of maximal subparts". The step `utf8StreamStep`
emits U+FFFD for a maximal subpart. It then processes the byte that ended that subpart
from the initial state. A conversion process must not consume a code unit that follows an
ill-formed subsequence and can begin a well-formed one. The `CharAccumulator` API has no
end-of-input call, so an incomplete sequence at the end of the input is never reported.

### Parser

| Lean name | Contract |
|---|---|
| `Parser_default_spec` | `Parser<C>::default()` returns a parser with `Abs p (initModel c0)`, where `c0 = C::default()`. A failure of `C::default()` propagates. |
| `Parser_advance_spec` | Premises: `Abs p m`, `osc_raw.len() < usize::MAX`, and a `ByteCharAdapted` instance equal to the release cast. Then `advance(p, performer, b)` satisfies `StepRealizes` with `specPure m b`. This is the full per-byte semantics. Suspected violation V6. |
| `Parser_advance_spec_no_lead_completion` | The same with one extra premise: a `BeginUtf8` call of `C::add` in this step does not return a character. This variant locates V6. Proving it does not establish `Parser_advance_spec`. |
| `Parser_ascii_advance_total` | With `C = AsciiParser` and a performer whose methods all return, `advance` returns for every invariant parser and every byte. Suspected violation V5. |
| `Parser_eq_spec` | If `C::eq` decides equality, then for `Abs p mp` and `Abs q mq`, `p == q` returns `mp = mq`. Suspected violation V4. |
| `Parser_eq_sound` | One direction of `Parser_eq_spec`: `p == q` implies `mp = mq`. |
| `Csi_sequence_spec` | From any invariant parser in `Ground`, the bytes `ESC [ ps f` make exactly one call. Here `ps` is over `0x30..=0x3b` and `f` is in `0x40..=0x7e`. The call is `csi_dispatch` with `csiParams ps`, no intermediates, and final byte `f`. The parser ends in `Ground` with the same accumulator. |
| `Osc_sequence_spec` | From any invariant parser in `Ground`, the bytes `ESC ] content t` make exactly one call. Here the content bytes are `≥ 0x20` and `t` is BEL (`0x07`) or ESC (`0x1b`). The call is `osc_dispatch` with the first 16 `;`-separated fields of `content`, and `bell_terminated = (t == 0x07)`. The parser ends in `Ground` after BEL and in `Escape` after ESC. |
| `Perform_default_methods_spec` | Every default method of `Perform` returns the performer unchanged. |

`csiParams ps` is an independent statement of parameter parsing. `;` separates
parameters and `:` separates subparameters. Each value is the saturating `u16` decimal
of its digits, and an empty value is 0. The first 32 values are kept with their grouping.
The ignore flag is set when there are more than 32 values. `CSI m` gives `[[0]]`.

Every reachable parser satisfies `Abs`: `Parser_default_spec` establishes it, and
each advance step preserves it. (Correction recorded 2026-12-15, see the change log:
`Parser_advance_spec` itself is refuted (V6); preservation is part of the proved
`Parser_advance_spec_no_lead_completion`, which needs its premises at every step, and of
the proof-role record `parser_advance_actual`, which needs no lead-completion premise.)

## Trusted boundaries

- Charon and Aeneas translate the extracted text faithfully.
- The adapted copies are equivalent to their release bodies. This is checked by native
  differential tests, not by proof.
- `ByteCharIsCast`: the contracts assume `byte_char b = Char.ofNat b`. This is Rust's
  `b as char` for a `u8`, which is U+0000..=U+00FF. The cast itself is outside the Lean
  model.
- Aeneas standard-library models of `Vec` (`new`, `len`, `push`, range indexing), slices,
  fixed arrays, `Array.repeat`, scalar arithmetic, casts and shifts. In the model,
  `Vec::push` fails only when the length would exceed `usize::MAX`. The premise
  `osc_raw.len() < usize::MAX` excludes that case. Real allocation failure and the Rust
  capacity limit (`isize::MAX` bytes) are not modelled.
- The generic `C` and `P` are Lean structures of functions. The contracts assume nothing
  about them except stated premises (`EqDecides`, `PerformTotal`). Performer methods in
  the model cannot mutate the parser, which matches Rust's borrow of `&mut self` and
  `&mut P` as disjoint values.
- `asciiAcc` uses `ok ()` as `AsciiParser::default()`. This is the derived default of a
  unit struct (`AsciiParser_default_spec` in the default profile). `advance` does not
  call it.

## Exclusions

- `Parser::new()`. Its signature returns `Parser` (= `Parser<Utf8Parser>`), which needs
  the non-extracted `utf8parse`. Its body is `Parser::default()`, so the intended contract
  is `Parser_default_spec` with `C = Utf8Parser`.
- `Utf8Parser::add`, `Utf8Parser` derives and `DefaultCharAccumulator` (an alias of
  `Utf8Parser`): the dependency `utf8parse` 0.2.2 is not extracted, and its body uses a
  `char` literal that Aeneas does not support. The contract is stated as
  `Utf8Accumulator_spec` and in prose.
- `Debug` for all types: formatter output is not modelled.
- The `core` feature (`ArrayVec` OSC buffer with 1024 bytes) and non-default feature sets.
- Release bodies replaced by adapted copies. Their correspondence is test-checked only.

## Suspected violations

V1–V3 (`Params::len`, `size_hint`, `PartialEq for Params`) are in the default
specification.

- **V4 — `PartialEq for Parser` compares unobservable storage.** Natural contract:
  `Parser_eq_spec`. Feed `ESC [ 5 m ESC` to one `Parser::<Utf8Parser>::default()` and
  `ESC` to another. Both are in `Escape` with empty intermediates, no parameters and
  `param = 0`, so their abstract states are equal. The first still holds the stale value
  `5` and a stale count slot in `Params`. The derived `==` returns `false`.
- **V5 — `AsciiParser` panics on non-ASCII lead bytes.** Natural contracts:
  `AsciiParser_add_spec` and `Parser_ascii_advance_total`. `AsciiParser` is documented as
  "Only allow parsing 7-bit ASCII". It is also `DefaultCharAccumulator` when the `utf8`
  feature is off. The state table sends bytes `0xC2..=0xF4` in `Ground` to `BeginUtf8`,
  which calls `AsciiParser::add`, and that is `unreachable!`. So
  `Parser::<AsciiParser>::default().advance(&mut performer, 0xC2)` panics. Rejecting the
  byte (no call, or printing U+FFFD) would meet the contract.
- **V6 — A character completed on `BeginUtf8` leaves the parser in `Utf8`.** Natural
  contract: `Parser_advance_spec` (design point: on `BeginUtf8`, if `C::add` returns
  `Some(c)`, print `c` and go to `Ground`). `perform_state_change` calls `process_utf8`,
  which sets `Ground`, and then overwrites the state with `Utf8`. Take a valid custom
  `CharAccumulator` that returns `Some(byte as char)` for every byte (Latin-1). For the
  input `C9 1B 5B 6D` (`É ESC [ m`), the parser prints `É`, then prints U+001B, `[` and
  `m`. The expected result is `É` followed by `csi_dispatch([[0]], [], false, 'm')`. The
  `CharAccumulator` documentation ("Return `None` when more data is needed") allows a
  `Some` on the first byte. `Utf8Parser` never completes a character on a lead byte, so
  the default configuration does not show this.
- **V7 — `Utf8Parser` consumes the byte that ends an ill-formed sequence.** Natural
  contract: `Utf8Accumulator_spec` (Unicode ch. 3, maximal-subpart substitution).
  `utf8parse` resets to its ground state on an unexpected byte without reprocessing it.
  With `Parser::<Utf8Parser>`, the input `C2 41` prints only U+FFFD; the expected output
  is U+FFFD then `A`. The input `E2 1B 5B 33 31 6D` prints U+FFFD, `[`, `3`, `1`, `m`
  instead of U+FFFD followed by `csi_dispatch([[31]], [], false, 'm')`. A `CharAccumulator`
  returns at most one character per byte, so a fix needs the parser to reprocess the byte
  (or an API change). This can only be shown natively; there is no generated target.
- **V8 — `Parser::<C>::new()` ignores `C`.** `new` is declared in
  `impl<C: CharAccumulator> Parser<C>` but returns `Parser` (= `Parser<Utf8Parser>`). So
  `Parser::<AsciiParser>::new()` returns a `Parser<Utf8Parser>`, and a bare
  `Parser::new()` needs a type annotation to infer the unused `C`. The natural contract
  "`Parser::<C>::new()` equals `Parser::<C>::default()`" fails at the type level. This is
  an API observation and has no Lean statement.

## Design log

1. **Source of the table.** `specTransition` mirrors the macro input line by line. It
   does not copy `table.rs`. The crate checks `table.rs` against the macro only by a
   native test.
2. **Crate versus vt100.net.** The specification follows the crate's own table where it
   differs from vt100.net, and where the crate documents or clearly intends the change:
   - Bytes `0x80..=0x9f` have no `Anywhere` transitions ("Only supports 7-bit codes").
     In `Ground` most C1 bytes are executed, and `0x90`, `0x9b` and `0x9d..=0x9f` are
     ignored. Bytes `0xa0..=0xc1` and `0xf5..=0xff` in `Ground` are ignored. `0x9c` (ST) still ends DCS and SOS/PM/APC strings, but not OSC strings.
   - BEL (`0x07`) ends an OSC string. Bytes `0x80..=0xff` are OSC data.
   - `:` (`0x3a`) is a subparameter separator in CSI and DCS parameters. vt100.net sends
     it to the ignore states.
   - Bytes `0xc2..=0xf4` in `Ground` start UTF-8 (`BeginUtf8`).
   - More than 32 parameter values, or more than 2 intermediates, set the ignore flag.
     Dispatch still happens. vt100.net keeps 16 parameters and drops the rest silently.
     It suggests flagging excess intermediates.
3. **`Utf8` state.** All bytes in `Utf8`, including CAN, SUB and ESC, go to the
   accumulator ("Utf8 characters are handled out-of-band"). The consequences for ESC
   inside a broken sequence fall under V7.
4. **`BeginUtf8` completion.** The natural contract treats `BeginUtf8` like `Utf8`: a
   completed character returns the parser to `Ground`. The release differs (V6).
   `Parser_advance_spec_no_lead_completion` keeps the positive result separable. It is
   labelled as a variant, not as a replacement.
5. **Ignore flag documentation.** The `hook` documentation names only the intermediates
   limit. The `csi_dispatch` documentation also names the parameter limit. The code sets
   the flag for both in `hook` and `csi_dispatch`, so the specification uses the fuller
   `csi_dispatch` wording for both.
6. **OSC fields.** The model keeps completed fields and the current field. The
   sequence-level statement is simpler: dispatch the first 16 `;`-separated fields of the
   content. After 16 fields, further `;` bytes are dropped and further data is not
   dispatched. The model's `oscCur` then holds unobservable bytes.
7. **Saturation.** `param` is `min(65535, 10·param + d)`. This equals the release
   sequence `saturating_mul(10)` then `saturating_add(d)`.
8. **Generic performer contract.** The replay form with an existential call list was
   chosen over a recording performer. It covers every `Perform` instance, including ones
   that fail. It pins down the order of calls, and it lets a performer method's failure
   abort `advance`, as a panic would in Rust.
9. **Equality.** As for `Params`, the natural `PartialEq` compares abstract states.
   Leftover parameters and intermediates in `Ground` are part of the model, even though
   no future input can observe them (the next sequence clears them first). An
   observational equality would be coarser still. The release already fails the finer
   model equality (V4).
10. **Resource premise.** `osc_raw.len() < usize::MAX` is the only premise not
    established by `Abs`. A long OSC string can make it false in the model, while real
    memory runs out much earlier.

## Change log (after the specification was frozen)

Recorded by the primary after the independent review on 2026-12-15. No contract
definition in `proofs/Specs.lean` was changed.

1. **Invariant preservation wording** (section "Parser"): the sentence claiming that
   `Parser_advance_spec` preserves `Abs` was corrected, because that contract is refuted.
2. **`Utf8Accumulator_spec` is unsatisfiable as a `CharAccumulator` contract.** For the
   input `[0xC2]` the required decoding is empty, so `add(0xC2)` must return `None`; for
   `[0xC2, 0x41]` the required decoding is `[U+FFFD, 'A']`, two characters from the single
   remaining `add` call, which can return at most one. The Unicode requirement (V7) is a
   property of the parser together with its accumulator (the interrupting byte must be
   processed again by the parser), not of `CharAccumulator::add` alone. The per-byte
   contracts (`Parser_advance_spec`, `specPure`) send every byte in the `Utf8` state to
   the accumulator and do not require reprocessing, so the proved step contract is
   consistent with the behaviour of ANSTYLE-PARSE-004. V7 therefore rests on native
   evidence and on the Unicode Standard, not on a Lean contract.
3. **Docstring nit:** `specPureRelease` is described in `Specs.lean` as used by the
   restricted variant; no contract uses it, only the proofs (`parser_advance_actual`).
4. **`Osc_sequence_spec` prose** (contract table) omits two parts of the Lean statement:
   the premise `content.length ≤ usize::MAX` and the conclusion that the accumulator is
   unchanged (`m'.utf8 = m.utf8`). `Specs.lean` is authoritative and unchanged.

