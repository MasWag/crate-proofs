# UTF-8 boundaries and string writer requests

After the [managed verification](../../README.md), run the supplement from
the version directory with `bash aeneas/stream/verify.sh`. It uses the same
locked macOS arm64 toolchain, default features and restored release. The two
public constructor bodies match the release. Their callees use the existing
[adapted metric scans](../../verification/adaptation/extraction.patch).

## What the proofs establish

For every Lean string whose UTF-8 byte length fits in Rust `usize`, the
[proofs](Stream.lean) check the following properties.

- `new_key` and `new_value` prove that the extracted
  `TomlKeyBuilder::new` and `TomlStringBuilder::new` preserve the input and
  compute exactly `keyInfo` and `valueInfo` on the UTF-8 bytes. These are
  the [same metrics](../profiles/default/proofs/Specs/Writer.lean) used by
  the managed style proofs. The [external model](FunsExternal.lean) treats
  `str::as_bytes` as returning the underlying Aeneas slice unchanged.
  Rust's standard library implementation is trusted.
- `length_bytes`, `source_bytes` and `suffix_bytes` connect the Lean
  string to a bounded Aeneas slice and every suffix supplied to the scanner.
  `scan_cuts` shows that the first non-plain byte is ASCII, so both ends of
  that byte satisfy Lean's UTF-8 position predicate. A fully plain suffix
  stops at the end. Each nonempty step advances.
- `body_total` and `full_body` check the outer loop modeled in Lean, calling
  the extracted `scan_escaped_chunk` and `short_escape`. The body finishes
  within one iteration per input byte. All three slice positions pass the
  UTF-8 boundary checks. Each iteration requests the maximal unchanged
  prefix and then the short escape or empty string, even for empty writes.
  `unicode_source` shows that each additional Unicode formatting request
  uses an actual control byte from the source.
- `first_error` and `writer_contract` apply to the modeled request sequence,
  including delimiters and optional newline. A returning callback may update
  state and report an error. Success attempts the entire sequence. Failure
  attempts the successful prefix and exactly the first failing request,
  preserving its error and resulting state. The model makes no assumptions
  about what bytes a callback actually appends.

## Evidence and limits

The [runner](verify.py) regenerates the managed model with the common
extractor and compares it byte for byte. It repeats the same Charon command
with the two constructors added, then uses Aeneas split-file generation
because the standard `str::as_bytes` call needs an external model. The only
external declaration must match that signature. The generated types and
functions are compiled unchanged alongside the explicit model. The runner
rebuilds the relevant proofs in a fresh directory, audits every listed
theorem and checks input stability. The [local run summary](summary.json)
for `stream-lvv5to9a` records eleven checked roots. Their transitive axiom
sets contain only `propext`, `Classical.choice` and `Quot.sound`.

The outer loop and callback executor are Lean models of the request order
in `src/string.rs`. They do not establish formal equivalence to the release
loop, trait dispatch, lower-level formatting calls or output of concrete
sinks. Unicode formatting is observed at the request boundary. The separate
[Creusot proofs](../../creusot/results.md) cover emitted bytes in an adapted
renderer. No new native comparison or TOML validity claim is made here.
