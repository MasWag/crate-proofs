# Aeneas coverage

The selected original release `TrieSetSlice::contains_u32` checks membership in the six supplied table slices. The model specifies word selection in all three regions, including absent sparse entries, and tests the corresponding low-six-bit position in the selected word. The total membership contract assumes the checked slices meet its shape condition. A separate theorem establishes rejection above U+10FFFF for unrestricted table contents.

The `contains_char` probe fails in Aeneas with “Unreachable” during translation of the `char as usize` path in `src/lib.rs:77–79`. The owned trie view preserves all six table sequences. Its `contains_u32` composes the view with the same membership contract. The owned trie builder, Unicode data conformance, and native behavior for malformed tables are outside this coverage.
