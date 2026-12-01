# Creusot fallback results

The fresh Creusot 0.14.0 run proved all 86 root goals across 25 generated files on `aarch64-apple-darwin`. Compilation and proving exited successfully, the prover cache was disabled, and the before and after fingerprints match. The read-only audit independently enumerated the Coma roots and checked every retained proof tree and Why3 session.

| Verified Rust adaptation | Checked result |
| --- | --- |
| `hamming` | Exact mismatch count on equal Unicode scalar lengths and `DifferentLengthArgs` otherwise. |
| `levenshtein` | Three-candidate Levenshtein prefix recurrence over the input strings' Unicode scalars. |
| `osa_distance` | Restricted-transposition prefix recurrence over the input strings. The implementation retains its extra unequal-current-character guard under this contract. |
| `damerau_levenshtein`, `damerau_linear_scalars`, `damerau_matrix_scalars` | The full last-occurrence Damerau recurrence over the input scalar sequences. The rolling implementation first establishes the reduced recurrence, and a checked lemma equates the reduced and full recurrences. |
| `jaro_pairs` | The least eligible unused right index for each left scalar, with the documented marker for an unmatched position. |

All listed bodies have checked termination in the selected model under their contracts. The [assumptions](assumptions.md) describe the external UTF-8 contracts and the vector model's abstraction of allocation failure and capacity-overflow panics. The [source correspondence](correspondence.md) gives each modeled domain and runtime change. Formal equivalence to the registry implementations remains open. The Damerau shortest-script theorem, complete generic traversal, Jaro–Winkler scoring, and exact binary64 results remain outside this evidence. The [coverage ledger](coverage.md) records the remaining obligations per API, including the Sørensen–Dice release counterexample.

## Native evidence

Both comparison suites passed all six tests under Rust 1.94.1. The Hamming, Levenshtein and OSA comparisons covered 609,961 ordered pairs plus UTF-8 boundary cases. The Jaro pairing comparison covered 14,641 pairs and compared reconstructed score bits with the release. The Damerau tests compared both adapted kernels and both release entry points with a bounded shortest-edit-script oracle over 14,641 ordered pairs, plus Unicode and hybrid-map collision cases. These are finite observations of the release.

## Local evidence

The [manifest](.work/runs/run-64yugy4z/result.json), [audit log](.work/runs/run-64yugy4z/audit.log), and [native test log](.work/runs/run-64yugy4z/native-tests.log) are retained in the local run directory. The [evidence summary](evidence/summary.json) records their digests. The workspace [runner](README.md) can reconstruct this evidence with the pinned installation.

The [archive descriptor](evidence/archive.json) identifies a verified local-only bundle in `.work/evidence-archives` containing the staged inputs, fingerprints, generated Coma, proof sessions, and native test logs.
