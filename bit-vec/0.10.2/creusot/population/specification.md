# BitBlock population counts, 2026-12-25

This selection extends the original operator-free contracts because the
primitive counting intrinsics can be modeled without interpreting arbitrary
generic shifts or arithmetic. The original profile remains reproducible.

For the five unsigned block types, let W be the width in bits (64 for usize
on the pinned target). Define P(x,n) recursively as the sum of bits 0 through
n-1. Prove by induction that 0 <= P(x,n) <= n. Require each release wrapper
to return P(x,W) or W - P(x,W), respectively, without truncation.

Trust boundary: ten external contracts for Rust's unsigned count_ones and
count_zeros methods supply those two mathematical values as u32. Creusot
does not prove Rust's intrinsic implementations. The wrappers and their
trait refinements must be checked, including the conversion to usize.

For any downstream implementation, require count_ones to be bounded by
every width permitted by its bits contract. The default count_zeros must
safely return an allowed width minus an allowed count_ones for that input.
This is a conditional result for implementors meeting the strengthened
count contract. Do not assume a fixed width for arbitrary implementations.
Whole-vector counting, padding, and allocation are outside this extension.
