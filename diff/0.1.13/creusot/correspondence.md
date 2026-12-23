# Source correspondence and trust boundary

The [registry lock](../source.lock.json) identifies diff 0.1.13. This
workspace is a verification fork of its library with a separate manifest,
Rust 2021 edition and no optional features. The release files remain
unchanged. The package uses Creusot 0.14.0. Neither the release-to-fork
correspondence nor agreement of the Creusot and Lean specifications
has been mechanically proved.

## Slice driver and table

The release uses a generic mapper over borrowed inputs. In the fork
[slice](src/api.rs) works on references and the string callers copy
payloads afterwards. Indexed scans replace zip, rev, take_while and count.
They consume equal tokens until the first mismatch or exhaustion. The
suffix scan excludes the entire prefix. Equality is defined on Creusot
deep models. Generic comparisons are assumed to obey the PartialEq
contract, so arbitrary nonreflexive or effectful comparisons are excluded.

[The table builder](src/dp.rs) combines Vec2 construction and nested
iteration. It appends each row in order, including zero borders, in place
of pre-filling a vector and setting interior cells. The flattened table
uses usize scores in place of u32.
The release reads a maximum through references. The fork compares values.
On the 64-bit target a representable product of the two augmented
dimensions implies the shorter middle length is below 2^32. LCS scores
are bounded by that length. The change still affects byte allocation and
the set of inputs that can be processed with finite resources.

The middle traversal gives the right side priority on ties. Reversal
is confined to the middle. The prefix and suffix keep the original order.
Equality of borrowed values in the model gives no raw pointer guarantee.
The native tests additionally check addresses of slice elements.

The successful-return domain uses arithmetic bounds and assumes valid
allocation layouts and available memory. In particular the augmented
length product for the full inputs is a conservative bound for the
trimmed table. This excludes [DIFF-001](../verification/findings/DIFF-001.md).
No change to the published crate or fix for oversized inputs is implied.

## Text APIs and modeled operations

[The text module](src/text.rs) calls the adapted slice driver and copies
the selected payloads into a second vector. This changes allocation and
copy timing. In lines, a checked split at the end replaces slicing at the
byte length. The marker is appended only after the regular line diff.

Two trusted adapters are limited to the standard library expressions
`input.chars().collect()` and `input.lines().collect()`. Creusot 0.14.0
does not supply IteratorSpec for these two foreign iterators. The first
adapter is assumed to produce exactly the sequence of Unicode scalar values.
The second is assumed to satisfy line_tokens. Its increasing boundaries
partition the scalar sequence at LF, drop the LF and at most one immediately
preceding CR, and preserve an unterminated tail. It creates no additional
token after a final LF. There are at most as many tokens as scalars.
The model describes contents of line slices only.

External specifications for str::as_bytes relate the result to UTF-8
encoding and identify a terminal LF with a final LF scalar. For a checked
split at the full byte length, str::split_at_checked is assumed to return
the full text and an empty string. The byte and string implementations of
the standard library are outside the proof. The diff logic, copy loop and
marker selection require their own checked obligations.

The contracts rely on Creusot and creusot-std, the Why3 models and the
selected solvers. Lengths in slice bounds count elements. The public
string wrappers use scalar counts, including for the conservative bound
on the number of line tokens. These bounds concern arithmetic in the
verification fork. They do not guarantee that an allocator can supply
the requested storage.
