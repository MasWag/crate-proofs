# Creusot contract interpretation

[Astra's specification](../SPEC.md) sets the observable targets for both verifiers. Sol writes the Pearlite annotations and Rust used to discharge them. The primary reviewer checks the release correspondence, contracts, prover sessions and native observations. Coverage is limited to the explicitly checked entries in [results.md](results.md).

The state of an argument list is an ordered sequence of encoded byte sequences. Cursor proofs must include out-of-range positions. Reading at i gives the optional bytes at i and advances to min(i + 1, usize::MAX) even in the absence case. Peeking preserves position. A parsed value exposes the bytes of its source. Contents, not allocation identity, are observed. A separate seek formula interprets the machine word as signed for relative arithmetic on the selected 64-bit target.

A first match starts at an in-range byte index whose next needle-length bytes are equal to the needle, with no match at a smaller index. An empty needle matches at zero. The repeating splitter requires a nonempty needle and retains an optional suffix. Returning an empty final field and being exhausted are distinct. For short flags, the maximal valid prefix is observed as scalars, while the invalid suffix is observed as bytes and delivered once. Advancing counts scalars rather than bytes. A caller that consumes a value should get the complete remaining byte suffix.

These targets do not postulate a cursor bound after a failed read or a digit after a standalone dash. See the [native observations](../verification/findings/README.md). In particular a conditional contract for a slice or splice must say when the index fits. Release correspondence and a contract's own proof obligations are separate questions.
