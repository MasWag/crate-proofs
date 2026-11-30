# Source correspondence

The [parent source lock](../source.lock.json) identifies the complete
unicode-ident 1.0.27 registry release. The preparation script
revalidates the release inventory, copies its Rust sources to a neutral
workspace and applies [source.patch](source.patch) with zero fuzz.
A byte comparison checks that `tables.rs` differs only in the three
`static` storage keywords changed to `const`. The masks, trie and
leaf bytes, and public Unicode version are preserved.

| Release operation | Operation in the verified adaptation |
| --- | --- |
| Cast the input `char` to an integer | Obtain the same scalar value through `u32::from(ch)` before the integer casts. The contract uses the scalar view of the public `char` argument. |
| Detect ASCII and test its mask | Call the same `is_ascii` and test the same `u128` mask with the same shift in a checked bitvector helper. |
| Read the first-level trie with `get(index).unwrap_or(...)` | Check the original trie length explicitly and select the same index or the same fallback. The original eager fallback read has a valid index and no visible side effect. |
| Compute the leaf byte offset | Preserve the original base and arithmetic. The proof checks the chunk and leaf bounds in the selected 64-bit model. |
| Read the leaf byte with `get_unchecked` | Use a checked indexing helper with a proved bound and a result tied to the exact array. |
| Test the shifted leaf bit | Call the same `u8::wrapping_shr` with the original modulo-eight count and check the same low bit in a bitvector helper. |

The Rust function signatures and identifier properties are the same.
The storage and indexing changes alter observable compilation and
performance properties outside the proof scope. The source review
connects the result and offset formulas to the release, but there is
no checked theorem comparing the complete original and adapted
implementations. The original unchecked read is not an executed
operation of the verified adaptation. The release and adapted full
native scalar comparisons record observations on the 64-bit host.

The release source has two distinct translation blockers in the pinned
Creusot. Removing the termination annotation exposes the unsupported
immutable static definition. Converting those declarations to `const`
and supplying the missing standard-library semantics exposes the unsupported
`char`-to-integer cast. A separate
termination probe also identifies `is_ascii`, slice `get`,
`get_unchecked`, and `wrapping_shr` as calls not marked terminating
in the released library models. The adaptation uses the explicit
models and checked indexing described above.
