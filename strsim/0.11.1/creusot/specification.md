# Creusot contract design for strsim 0.11.1

The [version specification](../specification.md) defines the intended results for every public algorithm. This profile retains its mathematical definitions, input domains and binary64 evaluation order. The following obligations distinguish what a Creusot body contract observes from what must be proved about its inputs and models.

## Integer distances

Use zero-based scalar indices and natural-number prefix lengths. For two Rust strings, the input sequence is the ordered sequence of Unicode scalar values in their UTF-8 encodings. A relation on abstract sequences requires a checked bridge to this observation for a string API claim. Valid values include NUL, non-BMP scalars and U+10FFFF. No sentinel represents an excluded scalar.

| API | Observable postcondition | Required connection |
| --- | --- | --- |
| `hamming` | Return `Err(DifferentLengthArgs)` exactly for unequal scalar lengths. Otherwise return `Ok` of the sum of the pointwise mismatch indicators. | Relate both actual `Chars` traversals to the input strings through their first `None`. |
| `generic_levenshtein`, `levenshtein` | Return the independent prefix distance `L(m,n)` defined in the version specification. | The computed cells refer to prefixes of the original inputs. Each comparison cost is one exactly when the actual Rust `ne` is true. The wrapper supplies the scalar sequences. |
| `osa_distance` | Return `O(m,n)` from the independent restricted-transposition recurrence. | When both crossed comparisons hold and the current characters are equal, two zero-cost diagonals bound the current ordinary candidate by `O(i−2,j−2)`. A checked redundancy lemma or equivalent VC accounts for the release's extra inequality guard. |
| `generic_damerau_levenshtein`, `damerau_levenshtein` | Return the shortest length of any edit script over insertion, deletion, substitution and adjacent swap, with unrestricted reuse of positions. | Check both attainment by a script and a lower bound for every script, or prove equivalence with a model that already checks these facts. |

An intermediate unrestricted-Damerau recurrence has a precise independent statement. Let `D(i,0)=i` and `D(0,j)=j`. For positive prefix lengths start with the ordinary three unit-edit candidates using `D`. Using one-based indices let `k` be the greatest index below `i` with `A[k]=B[j]`, and `l` the greatest index below `j` with `B[l]=A[i]`. When both exist include the candidate `D(k−1,l−1)+(i−k−1)+1+(j−l−1)`. Take the minimum. A body establishing this recurrence still needs the shortest-script theorem for the intended contract. Replacing the release's hybrid map or linear-space algorithm also requires a separate all-input correspondence argument for release coverage.

## Floating scores

The [similarity definitions](../specification.md#similarities) specify the bits in `f64::to_bits(result)` for every admitted input. Each conversion of a natural number and each primitive operation rounds to binary64, nearest with ties to even. Constants denote the Rust binary64 literals. A value bound, a real-valued expression or a prover's uninterpreted float result establishes a different property.

- For both normalized distances the two-empty branch returns positive one. Otherwise use the corresponding independent distance, scalar maximum length, rounded casts, division, then subtraction from one. The normalized Damerau release wrapper calls its private distance implementation directly.
- For generic and string Jaro, prove that the matching picks the first unused eligible index, that both flag sequences preserve the order of each input, and that the mismatch count compares the resulting ordered lists. The integer halving occurs before float arithmetic. Jaro–Winkler uses the strict rounded `0.7` threshold and a common prefix capped at four, followed by the sequence of primitive operations in the version specification.
- For Dice, the intended scalar-bigram coefficient has a [release counterexample](../verification/findings/STRSIM-001.md). An exact implementation characterization would use the same scalar-bigram multiset intersection but compare the filtered UTF-8 byte lengths with two and use their sum minus two in the denominator. It must also preserve the equality shortcut. Such a characterization has its own status.

## Proof premises and attribution

| Boundary | Premise or observation to review |
| --- | --- |
| Generic callbacks | Conversions, iterator operations including overridden consumers, and comparisons actually invoked terminate successfully and implement the declared sequence operations. Repeated traversal supplies the same finite sequence. Record any stricter type or callback premise. For Damerau, clones preserve the key and equality is an equivalence compatible with hashing. |
| Collection and arithmetic | Identify assumptions of the selected vector, map, allocator and integer models. Prove bounds for actual intermediate operations, including additions before minima, sentinel arithmetic, signed casts, allocation sizes and Jaro window endpoints. State a narrower sufficient input domain explicitly. |
| Source correspondence | Identify the exact release body, any annotation-only source comparison, and any changes to runtime code, generic bounds or call targets. A specialized body and the original public API have distinct evidence obligations. |
| Termination and success | Ordinary partial-correctness postconditions cover returning executions. Report termination and absence of modeled panics only as supported by the actual checked obligations. Allocation exhaustion and external effects follow the selected model. |
| Trust | Identify selected standard-library models and their guarantees in the result. Application code and model-equivalence lemmas require checked definitions and proofs. List missing relations as open. |
