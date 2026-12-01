# Verification results

The managed default profile passed on 2026-12-02 (Asia/Tokyo) on
`aarch64-apple-darwin`. It checked 18 adapted API contracts and audited 64 named
theorems. The [theorem inventory](theorems.json) identifies the Rust API
mappings, handler and cursor premises, and supporting lemmas.

| Coverage | Checked result |
| --- | --- |
| Generic byte-slice `next`, `next_back`, and `last` | For arbitrary bytes, the front and back steps select the corresponding token of the same UTF-8 partition, including malformed maximal subparts. The output follows the supplied total pure handler interpretation for the exact typed bytes or the error case. The steps preserve the remaining byte interval. Empty front and back calls return `None` and preserve the state without a handler premise. |
| Generic indexed `next`, `next_back`, and `last` | The result includes the original byte index. With the checked cursor bound, the front offset advances by bytes consumed at the front and remains fixed after a back step. The constructor establishes the bound and both steps preserve it. |
| Generic constructors, accessors, and cloning | Constructors establish the initial slice and handler, including the indexed zero offset. Accessors return their stated fields. Cloning preserves the slice and offset and uses the supplied successful handler clone. |
| Generic `size_hint` | The result is `(ceil(n/4), Some(n))` for `n` remaining bytes. Both values bound the count of pending tokens in the same partition. |
| Default `Utf8Handler::error` | The provided default returns the supplied successful three-byte handler result for `EF BF BD`. |

The proof verifies derived Rust inputs. The source changes, their correspondence
arguments, and the original extraction diagnostics are documented in
[verification/adaptations](../../../verification/adaptations/README.md).
Whole-program equivalence to the release remains unproved. The theorem premises
do not model callback effect counts, interior mutation, or reuse after a panic.
The concrete character-producing wrappers, valid-string iterator family,
`count`, and other unmapped APIs remain outside the proof scope.

## Native checks

The restored release passed two unit tests and two documentation tests.
The release and the final derived source each passed the same 1,661,733-input
oracle in forward, reverse, and mixed order. The harness also checked four
valid strings across all multibyte minimum-lead settings. Both release finding
reproducers passed their assertions. They capture
[stale byte indices after a caught handler panic](../../../verification/findings/UTF8-ITER-001.md)
and [offset documentation after reverse exhaustion](../../../verification/findings/UTF8-ITER-002.md).
These native runs establish the tested observations.

## Evidence

The profile uses Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a` and Charon
`08d7c9d50144bd84848212c24701253585e90d1f`, both unmodified. The tool lock pins
Lean 4.35.0, extraction Rust nightly-2026-09-17, and native Rust 1.94.1.

The accepted command `bash scripts/verify.sh --offline` wrote
`.work/runs/default-hxgh6o5m`. It regenerated the maintained Lean model byte
for byte, cleaned the local Lake package, rebuilt the proof modules and audited
each theorem transitively. The permitted axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The result contains identical before
and after input fingerprints
(`f4b349a3dbdad21792b8902d0831cc7ec534565a4f13f0950f490b0c2ffbeb5d`).

The [summary](evidence/summary.json) and [archive descriptor](evidence/archive.json)
identify the local verified and restored evidence. The run was kept local.
