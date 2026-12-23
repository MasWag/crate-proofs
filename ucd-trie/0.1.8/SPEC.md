# ucd-trie 0.1.8 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Decoding the set

Number each tree's slices by level, writing A for tree1_level1, B and C for the levels of tree2, and D, E and F for those of tree3. A word w represents the subset of positions j in [0,64) where floor(w/2^j) is odd. Repeated references to a word or page are allowed.

A well-formed representation provides at least 32 words in A. Every entry of B is a valid index into C. Every entry d of D selects a full page E[64d,64d+64) whose entries are valid indices into F. Missing top-level entries in B or D describe empty blocks. Unused trailing entries need no particular value.

For code point c in [0,0x10FFFF], put q = floor(c/64). Block q denotes the following word, using zero for a missing top-level entry.

| Block range | Word |
| --- | --- |
| 0 ≤ q < 32 | A[q] |
| 32 ≤ q < 1024 | C[B[q−32]] |
| 1024 ≤ q | F[E[64·D[floor(q/64)−16] + (q mod 64)]] |

TrieSetSlice::contains_u32 returns true exactly when c mod 64 belongs to that word's subset. This includes surrogate code points. For every u32 above 0x10FFFF it returns false even without well-formedness. contains_char uses the scalar's numeric value.

## Representation boundary

The public slices can be malformed. For example an empty A has no word for U+0000. No total lookup guarantee is required for a path with a missing directly indexed word. The chunk membership helper concerns a single arbitrary word. Proving it, validating complete lookup paths and showing that owned construction represents precisely its input set are distinct obligations.
