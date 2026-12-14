# Release extraction inventory

The [managed selection](../aeneas/profiles/default/extraction.json) follows the
original Rng methods and private helpers. The selected Clone impl copies the
seed. The explicit dependency selection supplies the standard library bodies
of wrapping_neg for three widths. No application axiom is needed for these
calls. See [results](../aeneas/profiles/default/results.md) for proof status.

## Excluded paths

On 2026-12-14 [the per-entry probe](../scripts/probe.sh) succeeded in Charon
and failed in the pinned Aeneas Lean translation on each of the 31 entries
below. Its local directory is `.work/probe-extra.H0qVIaFL`, with one log pair
per entry and an outcomes file with SHA-256
`fe7bbe7f661d88ccd20fb7b842e94d9a48855acaeed7dc98bbb353a6a1a5f8c3`.
The probe is diagnostic. Partial files are excluded from the proof.

| Entry or family | Observed translation obstacle |
| --- | --- |
| u8 through u128, i8 through i128, usize, isize | Internal error at each range macro invocation, with unresolved generic bound and panic formatting calls in partial output. |
| bool, digit, char, shuffle | Internal errors in the integer range call graph. |
| f32, f64 and both inclusive forms | Improperly typed constant value and invalid binary operation inputs for the floating-point scale. |
| choice, alphabetic, alphanumeric, lowercase, uppercase | Value and destination types differ during symbolic execution. |
| choose_multiple | Internal error and missing Item type variable during extraction. |
| fill | Unsupported nested borrows at the mutable chunk loop. |
| Rng::new and thread-local seed, get_seed, bool | Unsupported arrow types, including locally quantified regions in the thread-local path. |

For bool, additional built, elaborated and optimized MIR attempts still left
an untranslated u8 body. Monomorphization alone and with optimized MIR left
opaque formatting, bound and Option calls. In particular bool cannot be
counted by checking only a mathematical parity formula. Removing the generic
API or specializing it by hand would introduce a release-equivalence obligation.

The remaining free functions use the same thread-local helper. Default calls
Rng::new. Those calls are excluded by dependency review, without an individual
probe for every wrapper. Other derived and inherited trait operations have no
separate contract here. Other targets and feature sets remain out of scope.
Translation diagnostics do not establish an error in the Rust crate.

## Trait probes

[The trait probe](../scripts/probe-traits.sh) extracted the derived PartialEq
comparison, which is included in the final selection. Eq is a marker trait.
Default failed at the thread-local arrow types. Debug translated, but the pinned
Aeneas library's `Aeneas/Std/Core/Fmt.lean` lines 171–177 define
`debug_tuple_field1_finish` as unconditional success returning the original
formatter, ignoring the name and payload. Consequently this model cannot
establish the formatted output or actual writer error propagation. No Debug
claim is made.
