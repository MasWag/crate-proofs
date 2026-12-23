# Aeneas coverage

The selected original release methods return the stored handler and stored front offset. The contracts are stated for arbitrary generated iterator states. They make no claim about how those states evolve during iteration.

Generic forward and backward decoding were probed together with the pinned dependency's UTF-16 helpers. Aeneas reports `Unreachable` when translating the handler error call in `src/handler.rs` (lines 121–123), reached by both surrogate paths. The isolated remaining-slice profile emits an axiom for the unmodeled `core::slice::iter::Iter::as_slice`. The constructor probe terminates during symbolic translation, before usable Lean is generated. The forward and backward decoding, `new`, `size_hint`, `as_slice`, `count`, and concrete wrappers have no proofs in this profile.
