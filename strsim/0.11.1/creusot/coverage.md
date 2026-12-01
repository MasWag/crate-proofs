# Creusot fallback coverage

The table scopes the Creusot work against the [version contract](../specification.md). [Results](results.md) records the fresh run and its verdict. The [Aeneas profile](../aeneas/profiles/default/results.md) retains the proof of release `generic_hamming` and its own scalar-slice adaptation proofs.

| Release API | Creusot work and remaining obligation |
| --- | --- |
| `hamming` | The string adaptation uses an explicit UTF-8 scalar-step helper. The target checks the exact mismatch count or `DifferentLengthArgs` and loop termination. Release `Chars::next` fails the pinned verifier's iterator-model bound. |
| `levenshtein` | The string adaptation uses checked scalar collection and the release's single-cache update order over indexed slices. The target checks the independent prefix recurrence and loop termination when the sum of the scalar lengths fits `usize`. |
| `generic_levenshtein` | Unchanged source fails the `IteratorSpec` bound on generic traversal. Adding verifier-facing iterator and comparison model bounds permits translation, but generic `IntoIterator::into_iter` and `Iterator::count` still need callable contracts and stable trace observations across repeated traversals. The string adaptation covers concrete `char` comparisons. |
| `osa_distance` | The string adaptation checks the independent recurrence using the three-row update order and the release's extra inequality guard. The domains are a representable sum of the scalar lengths and representable right scalar length plus one. |
| `generic_damerau_levenshtein` | The scalar-slice matrix specialization targets the full last-occurrence recurrence for unrestricted Damerau–Levenshtein distance. The shortest-script theorem, original generic callbacks and release matrix correspondence remain open. |
| `damerau_levenshtein` | The string adaptation composes checked scalar collection with a rolling-row core for the reduced recurrence. A checked lemma equates the reduced and matrix recurrence models. The release's hybrid character map, all-input source correspondence and the shortest-script theorem remain open. |
| `normalized_levenshtein`, `normalized_damerau_levenshtein` | The pinned translator rejects release integer-to-binary64 casts. Exact bit-level normalization remains open. |
| `generic_jaro`, `jaro` | The scalar-slice pairing kernel targets the first eligible unused match and its window bounds. Matched-order disagreement counting, generic traversal, string release correspondence and the binary64 score remain open. |
| `generic_jaro_winkler`, `jaro_winkler` | These build on open Jaro scoring and additionally require an exact prefix, threshold and rounded boost. |
| `sorensen_dice` | The [UTF-8 byte-count counterexample](../verification/findings/STRSIM-001.md) prevents the intended scalar-bigram claim for the release. A byte-count implementation characterization and its binary64 evaluation remain open. |

The [boundary probes](probes/README.md) preserve diagnostics from the unchanged iterator calls.

Recursive Pearlite definitions, the Unicode bridge and distance helpers have their own goals. Generated equality and formatting obligations of the adaptation's error type are checked in the same run. The distance postconditions express the returned variant and count. They make no observation of formatter output.
