# untrusted 0.9.0 in Creusot

This independent profile checks the release bodies against the functional
observations in [SPEC.md](../SPEC.md). Read the termination column separately.
Aeneas coverage is unchanged. No publication or full-crate claim is implied.

| Release bodies | Checked observations | Explicit termination check |
|---|---|---|
| Slice::new, len, is_empty, as_slice_less_safe | Byte contents, length or emptiness | Yes |
| Slice::get, subslice | Exact success domain and returned element or range | No |
| Input::from (inherent), From<Slice>, into_value, len, is_empty, as_slice_less_safe | Contents and observations | Yes |
| From<&[u8]> | Exact byte sequence through Into | No |
| Reader::new, at_end | Original bytes and position zero, end iff position equals length | Yes |
| peek, read_byte | Byte test and exact one-byte transition, including unchanged error | No |
| read_bytes | Success iff mathematical position plus count fits the input, exact returned subsequence and cursor. Error leaves the reader unchanged even on usize overflow | No |
| read_bytes_to_end, skip_to_end | Valid initial cursor required. Both consume to the end and preserve the input. The former returns the suffix | No |
| Input::read_all, read_all_optional | For a callable FnOnce, a callback witness starts at zero on the supplied bytes. Errors propagate. Success requires the callback's final reader to be at its end, otherwise the supplied error is returned. None calls the callback with None | No |
| Reader::read_partial | Callback witness relates both reader states. Errors propagate. On success the callback must end at or beyond the initial offset within its final input. The returned pair contains that interval and the callback value | No |

For callbacks that replace the reader, end and range tests use the final
input. Comparing against the original bytes requires a preserving callback.
No callback implementation is assumed verified. The length bound exported by
Slice::data has its own proof goal. Contents do not imply pointer identity.

The remaining rows without termination checks prove partial correctness and
panic obligations under Creusot's library contracts. The pinned models lack
termination guarantees for calls including get, map, Into and Try. These rows
leave the termination requirement in SPEC.md open. Reader::skip itself remains
excluded because Result::map lacks a contract. The custom Input and Reader
Debug implementations call unmodeled formatter methods and are excluded too.
Generated trait checks do not establish rendered text.

## Reproduction

Use the version's pinned release extraction in ../.work/source and .crate
cache in ../.work/cache. Run in this directory with rustup on PATH, Python
3.12, native Rust 1.94.1 and the local Apple Silicon installation pinned in
toolchain.lock.json.

```sh
python3.12 scripts/annotate.py --check
python3.12 scripts/verify.py
```

The generator inserts proof imports, models, contracts and cfg exclusions in
the four SHA-256 checked files. The verification build adds DeepModel and
selects Creusot's contract-bearing PartialEq derive for the unit error type.
Native compilation retains Rust's original derive. No handwritten executable
body or signature is rewritten. No local trusted function or external
specification is added. The trusted base includes the compiler, Creusot and
its library models, Why3 and its solvers.

The runner stages a neutral temporary workspace, checks the generated sources,
toolchain and dependencies, compares all Coma roots with targets.json, and
checks uncached proof trees and Why3 sessions. Inspect .work/runs/run-*/result.json
and the adjacent logs. The --inventory option generates a candidate inventory
only. Native tests run separately on both the archived release and overlay,
including upstream tests and native/boundaries.rs.
