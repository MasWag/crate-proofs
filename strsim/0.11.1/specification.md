# strsim 0.11.1 functional contracts

These are verification targets. An accepted public theorem must refer to the extracted release entry point. A specialization, an adapted algorithm, or a theorem about a mathematical model has its own scope. Coverage and audited theorem names belong in the verification results.

## Inputs and observations

For string inputs, let `A` and `B` be the lists of Unicode scalar values returned by Rust `str::chars`, with lengths `m` and `n`. Preserve order, case, combining characters, and embedded NUL. The only whitespace processing occurs in Sørensen–Dice. UTF-8 byte lengths enter only the explicitly identified release behavior there.

For each admitted input state `s`, require `∃ v, extracted_call s = Result.ok v ∧ observes(v, model(s))`. Hamming's observable `v` is itself a Rust `Result`. Its length error is a successful return from the extracted function. For distances observe the unsigned integer's natural value. For similarities observe the binary64 bit pattern produced by the specified expression. Use correctly rounded binary64 conversions and round-to-nearest, ties-to-even after each written operation. Numeric bounds or agreement up to a tolerance are weaker properties.

Generic iteration contracts quantify over the elements returned up to the first `None`, with terminating iterator and comparison calls on the path actually used. Repeated passes must enumerate the same finite elements for the multi-pass APIs. For a list-valued model, comparisons must represent a fixed cross-type relation. Hamming and Levenshtein test Rust `ne`, Jaro uses `eq` for matching and `ne` for disagreements, and Winkler uses `eq` for prefixes. A lawful `PartialEq` makes `ne` the complement of `eq`. `Eq + Hash + Clone` for the generic Damerau API must model an equivalence relation, equal keys must hash alike, and clones must preserve their keys. Rust permits arbitrary code inside these operations. A theorem for all unconditional trait implementations would need to account for panics, divergence, and state changes.

Lengths and auxiliary allocation capacities must be representable for the selected target. Include allocation success when required by the execution model. Track any arithmetic or allocation premise per implementation, e.g. the generic Damerau matrix requires `(m+2)(n+2)` machine words on its nonempty branch. The optimized string Damerau path also uses signed indices and sentinel additions. A mathematical bound on the answer alone cannot discharge intermediate arithmetic. Record narrower sufficient domains as such. Hamming needs only a representable mismatch count for the prefix jointly consumed, including mismatches before a length error.

## Distances

| Public functions | Result |
| --- | --- |
| `generic_hamming`, `hamming` | If lengths differ, return `Err(DifferentLengthArgs)`. Otherwise return `Ok` of the number of indices with unequal elements, including `Ok(0)` for two empty inputs. |
| `generic_levenshtein`, `levenshtein` | Return `L(m,n)` from the prefix recurrence below. With lawful equality on a common alphabet this is the minimum number of single-element insertions, deletions and substitutions. |
| `osa_distance` | Return `O(m,n)` from the restricted adjacent-transposition recurrence below. |
| `generic_damerau_levenshtein`, `damerau_levenshtein` | Return the minimum number of insertions, deletions, substitutions, and swaps of adjacent elements transforming `A` into `B`. Every operation costs one, and later operations may edit elements already edited. Both entry points have the same observable distance, with separate implementation obligations. |

`L(i,0)=i` and `L(0,j)=j`. For positive `i,j`, set `L(i,j)` to the minimum of `L(i-1,j)+1`, `L(i,j-1)+1`, and `L(i-1,j-1)+[A[i-1] ≠ B[j-1]]`, with zero-based element indices. Define `O` by the same boundary and recurrence with `O` throughout. Include `O(i-2,j-2)+1` as a fourth candidate when `i,j ≥ 2`, `A[i-1]=B[j-2]`, and `A[i-2]=B[j-1]`. For example, `ab` to `bca` costs three under OSA and two under unrestricted Damerau–Levenshtein. Empty-to-sequence distance is its length for all three edit models. Triangle inequality is a property of unrestricted distance on a common alphabet with equivalence equality. OSA admits the counterexample `ab`, `ba`, `bca` with distances one, one, three.

## Similarities

`normalized_levenshtein` and `normalized_damerau_levenshtein` return `1.0` for two empty inputs. Otherwise return `1.0 - (float(d) / float(max(m,n)))` with the corresponding independent edit distance `d`. One empty input yields `0.0`.

`generic_jaro` and `jaro` return `1.0` for two empty inputs and `0.0` when exactly one is empty. For nonempty inputs, use radius `max(0, floor(max(m,n)/2)-1)` over mathematical integers. In increasing `A` index order, pair each element with the least still-unused equal `B` index within that radius, if one exists. Let `M` be the number of pairs. In each input, read matched elements in their own original order and count the positional disagreements `H` between these two lists. The release sets `T=floor(H/2)`, including for odd `H`. Return `0.0` for `M=0`. Otherwise, writing `f` for binary64 conversion, return `(((f(M)/f(m)) + (f(M)/f(n))) + (f(M-T)/f(M))) / 3.0`. A formula with the real half `H/2` is a distinct specification.

`generic_jaro_winkler` and `jaro_winkler` first compute the corresponding release Jaro score `s`. For `s > 0.7` (strict binary64 comparison), let `p` be the common-prefix length capped at four and return `s + ((0.1 * float(p)) * (1.0 - s))`. Otherwise return `s`.

`sorensen_dice` removes every scalar satisfying the pinned Rust `char::is_whitespace` from each input before constructing adjacent scalar bigrams. Write `X,Y` for the filtered lists. Define `I` as the sum over bigrams of the lesser of the two multiplicities. The bigram Sørensen–Dice contract returns `1.0` for equal filtered lists, `0.0` for unequal lists when either has fewer than two elements, and otherwise `float(2*I) / float((|X|-1)+(|Y|-1))`. The release uses UTF-8 byte lengths in its short-input guard and denominator. Its nonempty-bigram scores can therefore disagree with this contract. For `éé` and `ééé`, the intersection has one bigram, the total multiplicity is three, and the release denominator is eight. Keep any theorem characterizing the byte-count behavior distinct from a proof of the bigram coefficient.

## Supporting interfaces

`StrSimError::DifferentLengthArgs` is the sole public error variant. `HammingResult` is the public alias for `Result<usize, StrSimError>`. Formatting with `Display` writes `Differing length arguments provided` and propagates a formatter write error. The derived `PartialEq` and `Debug` implementations and the `std::error::Error` implementation are ancillary interfaces. A distance theorem alone grants no coverage to those trait implementations.
