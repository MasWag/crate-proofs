# Contracts for the Creusot investigation

The subject is the no-feature release of `utf8_iter` 1.1.0 with `utf_types` 1.0.0. The checked [Aeneas results](../aeneas/profiles/default/results.md) identify the earlier generic byte contracts. This specification defines the additional observations a Creusot result would need to establish to extend that coverage.

## Word and error intervals

For a byte string B of length n, define valid words by the following rows in hexadecimal. T ranges over 80–BF. Every range includes both endpoints.

| Width | Bytes |
| --- | --- |
| 1 | 00–7F |
| 2 | C2–DF T |
| 3 | E0 A0–BF T, E1–EC T T, ED 80–9F T, EE–EF T T |
| 4 | F0 90–BF T T, F1–F3 T T T, F4 80–8F T T |

Starting at zero, record each token's byte interval [i,j). If B starts a complete valid word at i, consume that word. Otherwise let k be the longest available proper prefix of any valid word beginning at i, measured in bytes. Consume max(1,k) bytes as one error. End at n. An error leaves its first interrupting byte available for the next token. For example F4 8F BF 41 consumes three bytes on error, while F4 90 BF 41 consumes one byte on its first error.

The independent scalar specification uses integer arithmetic. At width one return the byte. Otherwise take the first byte modulo 32, 16 or 8 for widths two, three or four. For each continuation b replace the accumulator s by 64s + (b modulo 64). A typed conversion must give that exact scalar, establish its Unicode scalar range and retain the byte order. In particular EF BF BD denotes a successful U+FFFD scalar. Release conversion bodies belong to the dependency.

## Iterator observations

Let [f,b) be the pending byte interval, bounded by endpoints of the original partition. Construction establishes [0,n). Empty calls from either end return None and preserve [f,b). For all other calls let [i,j) be the selected original token. Forward stepping selects i=f and changes the state to [j,b). Backward stepping selects j=b and changes it to [f,i). Both indexed methods return i in their pair. The remaining slice or string equals B restricted to the new interval. The offset always equals the current f. Proving preservation for arbitrary reachable endpoints supports any interleaving of successful steps. Each sum or difference in usize must be representable, including for maximum-length input.

| Release target | Additional contract |
| --- | --- |
| `Utf8Chars`, `Utf8CharIndices`, `Utf8CharsEx` | Return the exact scalar on a valid word and U+FFFD on error. Extension methods establish the matching initial iterator. |
| `ErrorReportingUtf8Chars`, `ErrorReportingUtf8CharIndices` | Return Ok(scalar) or Err(Utf8CharsError) according to token validity. |
| `CharsWithHandler`, `CharIndicesWithHandler` | On valid Rust strings all tokens are complete valid words. Dispatch the exact original bytes to the matching width callback. Every unchecked read or payload constructor must satisfy its entry condition. |
| `CharsWithHandler::next_with_minimum_lead` | On valid input and a `LeadForMultiByte` threshold, select the first pending word whose first byte is at least the threshold. Consume through that word, dispatch once and leave its suffix. If no word qualifies, exhaust without dispatch. A byte-wise scan can pass temporarily through a word interior. |
| `count`, `last`, `size_hint` | Count the pending tokens. Valid-string count invokes zero handlers. Optimized last performs one back step. For m pending bytes, the hint is (ceil(m/4), Some(m)) and bounds the pending token count. |

For a generic callback, total success is conditional on successful termination of the dispatched operation. A pure output model describes a narrower domain than Rust callbacks with interior state. Callback invocation multiplicity or observable side effects require an explicit trace or state-transition contract. For `count` on the arbitrary-byte generic iterator the inherited default may invoke callbacks. The reverse-exhaustion documentation and caught-panic findings describe separate observable behavior. [Finding 001](../verification/findings/UTF8-ITER-001.md) · [Finding 002](../verification/findings/UTF8-ITER-002.md)

## Proof boundaries

Record for each selected item the exact generated body, contract, termination goals, dependencies, and any trait refinements. A forward `IteratorSpec` needs a relation between initial state, produced sequence and final state including empty production and composition. A generic collecting or counting caller needs a checked connection to that relation. Reverse selection requires its own relationship to the original partition.

The abstract model of a valid Rust string needs a defined observation of its UTF-8 bytes or ordered scalar values. Using both observations requires a scalar-to-byte encoding relation. Record the specific standard-library contract used for `str`, slices and `char` and the premises that each caller proves. A proof about a scalar number alone leaves the Rust character conversion open. Standard-library assumptions do not license an assumption about `utf_types` constructors, decoders or handlers.

Record equivalence of a Pearlite specification to the independent word grammar, and correspondence of any adapted runtime body to the pinned release, as separate obligations. A theorem in the earlier Lean environment does not discharge a Creusot call obligation. Native differential comparisons provide finite observations for the compared implementations.
