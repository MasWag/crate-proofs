# Optimal string alignment scalar-slice adaptation

[osa.rs](osa.rs) specializes the body of `strsim::osa_distance` from the
locked 0.11.1 archive to two `&[char]` inputs. The release body is in
`src/lib.rs`, lines 300–337. The SHA-256 of that release file is
`6f0b31f95526ccc0a88ed788b6be9b929bd8ee32fd0c3f38b0399cb7e63954e3`.
The SHA-256 of the adaptation is
`8cce2577ce12c93cf0226805a1d8dd9c8c9bd0ca2d6bffe3ffa0853915e05585`.

Compare the two bodies on slices containing the scalars that the release
would obtain from `str::chars()`. Indexed loops replace the nested
`.chars().enumerate()` loops. The width remains `b_len + 1`. An explicit
push loop creates the same two ramps and zero-filled scratch row as the
release range collections and `vec!` expression. It changes the allocation
sequence. The three rows still rotate through the same positions after each
outer iteration, using moves in place of the two swaps.

The ordinary cell uses the same three candidate costs and sets the substitution
cost to zero for equal scalars and one otherwise. The transposition helper
preserves the release's positive-index guards and its condition that the current
scalars differ. When those guards hold, the preceding scalars are at `a[i - 1]`
and `b[j - 1]`, so the helper can read them directly. The release initializes
the saved preceding scalars to `char::MAX`, but reads neither sentinel on the
first row or first column. A real `char::MAX` occurring in the input is treated
as ordinary data. The adapter computes the optional minimum before writing
the current cell once. The release writes the ordinary minimum first and
then updates the same cell when the transposition candidate applies.

Lean proves that the extracted adapter terminates successfully with the
independent OSA prefix recurrence when the row width and combined scalar
length are representable as `usize`. The mathematical recurrence permits a
transposition candidate when the two current scalars are equal. The proof
shows that in this case a matching crossed pair implies that the previous
scalars are equal as well, and the two zero-cost diagonal steps make the
transposition candidate redundant. Release correspondence is a source
argument with differential tests. Formal equivalence to the release string
entry point, UTF-8 iteration, and real allocation behavior remain outside
the theorem.

[osa-native.rs](osa-native.rs) compares all 24,336 ordered pairs of strings
of length at most three over ASCII, an astral scalar, the maximum Unicode
scalar, and a combining mark. A separate check uses `CA` and `ABC` to
distinguish OSA distance three from unrestricted Damerau–Levenshtein distance
two.
