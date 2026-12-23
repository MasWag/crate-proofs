# strsim 0.11.1 native findings

| Record | Classification |
| --- | --- |
| [STRSIM-001](STRSIM-001.md) | Implementation bug in Unicode Sørensen–Dice scores |
| [STRSIM-002](STRSIM-002.md) | Documentation mismatch in the Jaro–Winkler README example |
| [STRSIM-003](STRSIM-003.md) | Stable-traversal contract boundary for borrowed generic inputs |

Run `bash verification/findings/reproduce.sh` from the version directory.
The script checks the release archive against [source.lock.json](../../source.lock.json),
compiles the unmodified release directly with `rustc +1.94.1`, and checks the
expected failing cases in debug and release. It downloads the pinned archive
only if the local copy is absent. The invocation avoids inherited Cargo
configuration and prints the compiler identity and fresh local evidence path.

## Finite differential evidence

The [native probe](differential.rs) enumerates the 121 strings of length 0
through 4 over `['a', 'é', '\u{10ffff}']`, yielding 14,641 ordered pairs. Both
profiles agreed with the following references for all tested pairs.

- Hamming by counting unequal positions or returning the length mismatch error.
- Levenshtein and OSA by full-table prefix recurrences.
- Generic and optimized Damerau–Levenshtein by shortest paths in a finite graph
  of actual unit edits (insertion, deletion, substitution, adjacent swap).
  The graph uses the same alphabet and limits intermediate strings to six
  scalars. An optimal script of cost at most four between two length-at-most-four
  strings cannot exceed six scalars. An excursion to seven and back would
  take at least six insertions and deletions.
- The normalized Levenshtein and Damerau–Levenshtein scores by applying the
  public normalization to those reference distances.
- Generic and string Jaro by per-scalar queues of positions in the right
  string, and Jaro–Winkler by the strict 0.7 threshold and capped prefix boost.
  The reference floors half the mismatch count, as the RapidFuzz C++
  implementation does. [RapidFuzz Jaro implementation](https://github.com/rapidfuzz/rapidfuzz-cpp/blob/main/rapidfuzz/distance/Jaro_impl.hpp)

The generic probes use stable borrowed vectors of `char`. A separate
96-scalar reversal exercises growth and collisions in the optimized
Damerau–Levenshtein character map and agrees with the release generic
implementation. The Jaro/Winkler comparisons also check the score bounds.
The finite enumeration includes empty input and the scalar sentinel
`U+10FFFF`. Scores and distances also depend on untested larger inputs,
including potential machine-integer limits and floating-point rounding.

The Unicode Sørensen–Dice result differed from the scalar-bigram multiset
reference on 6,804 of the 14,641 pairs. A second enumeration over
`['a', 'b', ' ']` agrees on all 14,641 ordered pairs, including repeated
bigrams and whitespace filtering.

This is native evidence and source analysis. It makes no formal coverage
claim. Reproduction on 2026-12-01 used rustc 1.94.1
(`e408947bfd200af42db322daf0fadfe7e26d3bd1`) on `aarch64-apple-darwin`, with
overflow checking enabled in debug and disabled in release. The native probe
SHA-256 is `dd2513764d3454b473d0a3567084852df3919200566d9455542a2e62dfcecd18`.
Both per-profile `differential.log` files have SHA-256
`7c1086cc637cf5ae30ed404a884178df8535329e0ec9845a4c32a5b9ec17442b` and are
available locally under `.work/native-findings.My4TFs`.

An earlier run using rustc 1.100.0 produced the same observations in both
profiles. Those original logs are retained locally under
`.work/native-findings.KCP7ig`.
