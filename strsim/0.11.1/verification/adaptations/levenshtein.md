# Levenshtein scalar-slice adaptation

[levenshtein.rs](levenshtein.rs) specializes the single-cache algorithm
from the locked strsim 0.11.1 `generic_levenshtein` body at
`src/lib.rs:233–259` to two slices of Rust `char`. The corresponding
release function `levenshtein` calls the generic body on repeatable
traversals of the input strings. The adapter consumes the scalars directly.

The release counts the second traversal input and initializes the cache
from a range. The adapter reads the second slice's length, initializes the
same values via pushes, and uses indexed loops for each row. It preserves
the boundary values, cache lookup and overwrite order, mismatch cost and
minimum of the three candidates. It expands the costs and minimums into
scalar branches. The construction changes allocation and traversal behavior.

The [Lean theorem](../../aeneas/profiles/default/proofs/Proofs/Levenshtein.lean)
proves total success with the independent prefix-distance recurrence when
the sum of the input scalar counts fits in a `usize`. Release correspondence
uses the source argument above and the native control. Equivalence to the
release entry points, UTF-8 iteration, and behavior of the real allocator
remain outside the checked theorem.

[levenshtein-native.rs](levenshtein-native.rs) compares 609,961 ordered
pairs of strings of length at most four, using ASCII, a precomposed
accented character, a combining mark, NUL, and an astral scalar.
