# anstyle-parse 1.0.1 adapted profile: results

## Local replay on 2026-12-23

The isolated offline run `adapted-9vheaduo` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 16 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
This audit covers adapted code and supporting lemmas. Formal equivalence to the release is outside this result.
The local receipt is `.work/runs/adapted-9vheaduo/result.json`
(SHA-256 `155b062a1798de48c41c65c97f729431f54047618611b5e92e6139c7c3ac31b6`).

## Earlier evidence

Managed run `.work/runs/adapted-tcrcnb2t` passed on `aarch64-apple-darwin` on 2026-12-15
with `PATH=/opt/homebrew/opt/rustup/bin:$PATH bash scripts/verify.sh --profile adapted
--offline` from the version root. It derived `.work/adapted` from the release and the two
add-only patches (`scripts/prepare-source.py`, checked again before and after), ran the
native differential tests (8 passed), regenerated `AnstyleParseAdapted.lean` byte for
byte, rebuilt with standard Lake, audited the 16 theorems in `theorems.json` (only
`propext`, `Classical.choice`, `Quot.sound`) and found identical input fingerprints
(`inputs-before.json` SHA-256
`07ca47b0791954d1f3ef26684a04c30a5461233504d8cb25ea89571adf1c4e20`; `result.json`
SHA-256 `b92a46bde7975ee9273ed99baefc663d3f16481cb356a7dfcf0a07c82eb5ae4e`).

These theorems are about **adapted copies**, not release bodies. `adapted-source.json`
lists each copy, the release lines it mirrors and the reason. The copies change only
constructs Aeneas cannot translate (`transmute` in `unpack`, `MaybeUninit`/raw pointers
in `osc_dispatch`, `u16::saturating_mul`, `Vec::clear`, `byte as char`, tuple/`Vec`
`Default`/`PartialEq`, variables named `state`/`params`). Release functions they call
(`Params::{push, extend, clear, is_full}`, `Parser::{process_utf8, params,
intermediates}`, `STATE_CHANGES`) are extracted from unchanged text. Correspondence of
each copy to its release body rests on the native differential tests (exhaustive for
`unpack`, `state_change`, both `TryFrom`s, the saturating rewrite and the cast; 8000
random byte streams plus directed sequences for `advance`, with identical performer
calls and `==`-equal parsers after every byte). That is not a formal equivalence proof.
No theorem here is mapped in `proofs.toml`. Earlier passing runs `adapted-agflfedi`,
`adapted-0umkll6k` and `adapted-g59959an` preceded the review fixes and are superseded.

## Proved (scope `private-model`)

| Adapted function | Theorem | Guarantee | Premises |
| --- | --- | --- | --- |
| `state::state_change` | `stateChange` | for all 16 states and 256 bytes the result equals `specTransition`, written from the `generate_state_changes!` input (kernel-checked comparison of the whole table) | none |
| `TryFrom<u8>` for `State`, `Action` | `stateTryFrom`, `actionTryFrom` | `Ok` in documented discriminant order for 0..=15, else `Err(raw)` | none |
| `Params::iter`, `IntoIterator for &Params` | `paramsIter`, `paramsIntoIter` | iterator over the same value before the first parameter | `ParamsRepr` |
| `Perform` default methods (release bodies) | `performDefaults` | each returns the performer unchanged | none |
| `Default for Parser<C>` | `parserDefault` | abstracts to the initial model; a failing `C::default()` propagates | none |
| `PartialEq for Parser<C>` | `parserEqSound` | always returns; `true` implies equal abstract states | `C::eq` decides equality (`EqDecides`); both parsers satisfy `Abs` |
| `Parser::advance` over `ESC [ params final` | `csi_sequence_spec` | from the ground state, exactly one `csi_dispatch` with `csiParams` (split on `;`/`:`, saturating decimals, first 32 values, ignore flag beyond), no intermediates, final byte; ends in `Ground` | `Abs`; state `Ground`; parameter bytes in 0x30..=0x3b (no private markers or intermediates); final byte in 0x40..=0x7e |
| `Parser::advance` over `ESC ] content BEL/ESC` | `osc_sequence_spec` | exactly one `osc_dispatch` with the first 16 `;`-separated fields and the bell flag; ends in `Ground` (BEL) or `Escape` (ESC); accumulator unchanged | `Abs`; state `Ground`; content bytes ≥ 0x20; content length ≤ `usize::MAX`; terminator 0x07 or 0x1b (the `\` of `ESC \` is not covered) |
| `Parser::advance` | `parser_advance_spec_no_lead_completion` | for any accumulator `C` and performer `P`: exactly the specified performer calls (exit, transition, entry actions; parameter, intermediate and OSC bookkeeping; 32/2/16 limits; saturating parameters), replayed through `P` so performer failures propagate, and the next parser abstracts to the specified model | `ByteCharIsCast` (`u8 as char` boundary); parser satisfies `Abs`; `osc_raw.len() < usize::MAX`; a `BeginUtf8` call of `C::add` in this step returns no character |

## Refuted contracts and records

| Contract | Theorem | Counterexample | Finding |
| --- | --- | --- | --- |
| `Parser_advance_spec` (Ground after a character completed on `BeginUtf8`) | `parser_advance_spec_false` | accumulator returning `Some` on every byte, byte 0xC2 from the initial state: the parser ends in `Utf8` | ANSTYLE-PARSE-005 |
| `Parser_ascii_advance_total` | `parser_ascii_advance_total_false` | byte 0xC2 from the initial state reaches `AsciiParser::add`, which panics | ANSTYLE-PARSE-003 |
| `AsciiParser_add_spec` (release body) | `asciiParserAdd_refuted` | `add` fails with `panic` for every byte | ANSTYLE-PARSE-003 |
| `Parser_eq_spec` | `parserEq_refuted` | the initial parser and one with a stale `params[0] = 5` have the same model but `==` is false | ANSTYLE-PARSE-002 |
| record | `parser_advance_actual` | same statement as `Parser_advance_spec` against `specPureRelease` (defined in `Proofs/Advance.lean` by the proof role, not in `Specs.lean`), proved without the lead-completion premise | — |

## Not proved

* `Utf8Accumulator_spec` is not satisfiable by any `CharAccumulator` (see the change log
  in `specification.md`); the Unicode requirement is a parser-plus-accumulator property.
  The proved step contract sends every `Utf8`-state byte to the accumulator and is
  therefore consistent with ANSTYLE-PARSE-004. It also has no generated target here;
  `Utf8Parser::add` is covered by the Creusot profile (`../../../creusot/results.md`).
* The step theorem `advance_step` (helper, not in the inventory) is the record statement
  against `specPureRelease` with `ByteCharIsCast` needed only on `Print` steps and the
  OSC bound only on `OscPut` steps; `parser_advance_actual` is its corollary.

## Limits of the differential evidence

* The `advance` comparison uses only the default `Utf8Parser` accumulator and a recording
  performer. `Utf8Parser` never completes a character on a lead byte, so the
  first-byte-completion path (ANSTYLE-PARSE-005) is never compared; its release
  behaviour rests on the native reproducer in `verification/native`.
* `eq_adapted` is compared with the derived `==` only on pairs of parsers that are equal
  (release and adapted parser after the same input), so the `false` branch is not
  differentially tested.
* `iter_adapted` and `params_into_iter_adapted` are compared on one parameter list.
* Only default features were exercised; the `core` feature path (`ArrayVec`) is excluded.
