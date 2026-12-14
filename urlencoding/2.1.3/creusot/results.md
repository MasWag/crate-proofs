# urlencoding 2.1.3 with Creusot 0.14.0

The earlier [Aeneas results](../aeneas/profiles/default/results.md) stop
at unsupported string conversions, opaque library calls and callbacks.
No wrong encoding or decoding result caused those gaps. Creusot also
encounters obstacles on the original bodies. The [front-end probes](scripts/probe.sh)
expose missing DeepModel support for derived comparisons and then a missing
IteratorSpec for SplitN. Several string and iterator operations lack usable
contracts. The successful proof concerns a [verification fork](correspondence.md).

## Checked contracts

- [Encoding](src/encode.rs) covers encode_binary and encode, exact uppercase
  percent escapes, and borrowing exactly for all-safe input. The ASCII
  precondition of unchecked conversion is discharged at the call sites.
  Encoded::new and str preserve the wrapped value. The to_str, to_string
  and append_to contracts relate output to a byte view permitted by AsRef.
  The append proof preserves the old prefix. Two concrete string clients
  exercise the generic contracts.
- [Decoding](src/decode.rs) covers decode_binary and decode, including
  overlapping malformed escapes, case-insensitive digits and the ownership
  choice. With the stated standard UTF-8 contracts, failure retains the
  entire decoded byte sequence. Loop invariants bound output length by
  consumed input. The original NeverRealloc guard is outside this proof.
- [Streaming](src/writer.rs) covers the adapted encode_into driver. The
  request log records maximal safe runs and individual escapes, skip
  behavior, and the exact first error including its failed call. No calls
  preserve the sink unchanged. A limited sink checks the trait contract
  and refinement. Other sink effects are abstract. The original append_string
  helper is replaced by a scan and direct append operations.

These are partial correctness results under the [library assumptions](correspondence.md).
They exclude resource exhaustion, pointer identity, derived traits,
the concrete Encoded::write and Display::fmt integrations, and arbitrary
IO effects. Equivalence to the release or to the Lean specifications has
not been proved. The fork changes the allocation timing described in
[URL-001](../verification/findings/URL-001.md). That release discrepancy
is independent of the proof gaps.

## Reproduction and evidence

On 2026-12-14 the [integrated run](evidence/summary.json) on Apple Silicon
closed 98 of 98 [root obligations](targets.json) across 33 Coma modules
with the prover cache disabled. Both the proof trees and Why3 sessions
were checked. The input hashes matched before and after the run. These
counts include helpers, client checks and a trait refinement.

Separately, Rust 1.94.1 passed both [native tests](native/comparison.rs)
in debug and optimized builds. Each build compared 150,950 inputs against
the release, including every pair of bytes and every two-byte suffix after
a percent sign. Selected cases exercised short writes, injected failures
and formatter callbacks. No new discrepancy was observed.
