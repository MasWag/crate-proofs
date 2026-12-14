# Alignment specification for diff 0.1.13

The default profile targets `aarch64-apple-darwin`. The independent Lean model
in `Specs.Codec` uses natural numbers for indices and scores. It describes the
two middle slices after the common prefix and suffix have been removed.
An index refers to a position within one of these slices.

## What counts as an optimal alignment

Fix any Boolean comparison matrix `eq`. A path through prefixes of lengths
`i` and `j` starts at (0, 0). Each move consumes the next element on the left,
the next element on the right, or one from each side. The paired move is legal
only if the two positions compare true. Its score is one. Single moves score
zero. `Alignment eq i j k` means that such a path scores `k`. `Optimal` requires
both a witness and an upper bound on every competing path. With equality as
the comparison, this maximum is the longest common subsequence length. The
model needs no transitivity or reflexivity assumption.

For lengths `m` and `n`, `Table eq t m n` requires zero scores along the top
and left borders. At each interior position (i + 1, j + 1), the score is
one plus the northwest score if `eq i j` holds, and the greater of the north
and west scores otherwise. The requirement applies only inside this finite
rectangle. `cell_optimal` proves the induction step against the path definition.
Removing the last element of either prefix loses at most one paired move.
This bounds even paths that skip a matching endpoint. `Table.optimal` extends
the result to every cell, including empty prefixes.

`Specs.Trimming` connects the middle score to the full inputs.
`trimming_optimal` proves that a matched prefix of length p, an optimal
middle alignment scoring k, and a disjoint matched suffix of length s
give a global optimum of p + k + s. The middle comparison matrix shifts
both indices by p. Any competing alignment loses at most p pairs when
the first p positions on both sides are discarded, since paired indices
increase strictly on both sides. Neither matched run needs to be maximal.

## Traceback and output order

Walk backward from (m, n). With a nonempty right prefix, choose Right if
the left prefix is empty or moving west preserves the score. Otherwise,
with a nonempty left prefix, choose Left if the right prefix is empty or
moving north preserves the score. Take Both in the remaining interior case
and stop at the origin. Thus a tie favors Right during the backward walk.

`Trace` records indexed fragments in forward order, appending each chosen
fragment after the trace of its predecessor. `Table.traceback` proves that
every table satisfying the recurrence admits a trace under this rule.
The left projection enumerates exactly 0 through m − 1 in order, and the
right projection enumerates exactly 0 through n − 1. An empty side projects
to the empty list. Each Both pairs matching positions, and their count is
optimal. These are mathematical results conditional on the table equations.

## Contracts for extracted helpers

The extraction inputs are in `verification/adaptation/src`. Each contract
requires successful return in the Aeneas model under the stated premises.

| Helper | Inputs and observable behavior |
| --- | --- |
| `common_run` | Given a Boolean slice, return the number of initial true entries. All earlier entries are true and the next entry, if present, is false. The release compares forward for the prefix and backward on the remaining slices for the suffix. Each comparison stream stops at the shorter input. |
| `Vec2::new` | If cloning succeeds with the original value and the dimensions multiply within `usize`, retain the dimensions and repeat the value exactly that many times. |
| `Vec2::get`, `Vec2::set` | Given storage of length rows × columns and in-bounds coordinates, read or replace the element at row × columns + column. A write preserves dimensions and every other element. |
| `fill_cell` | Given a correctly shaped table and in-bounds destination (i + 1, j + 1), use its actual northwest, north and west entries and a supplied comparison bit. On a match, the northwest score plus one must fit in `u32`. Replace just the destination with the recurrence value. |
| `traceback_step` | For any two `usize` cursors and three `u32` scores, return the specified move and decrement exactly the consumed cursors. Scores for absent neighbors are irrelevant. A move only has the optimality interpretation when supplied with consistent scores. |
| `newline_sentinel` | For two optional last bytes, choose Both if both are LF (10), Left or Right if just that side is LF, and Done otherwise. A missing byte includes the empty-string case. Done denotes no extra fragment. |

## Release boundary

The adapters expose the private table operations, isolate one table update,
supply comparisons as data, and separate traceback decisions and the line
sentinel from fragment construction. The model does not establish that
`do_diff` supplies the intended comparisons, computes both trimmed lengths,
fills an entire table without overflow, reads each score correctly during
traceback, or reverses and joins the fragments as specified. The model also
does not cover arbitrary mapper effects, allocation failure, UTF-8 splitting,
or appending the actual empty line fragment. The public `slice`, `chars`
and `lines` functions have no end-to-end implementation contract here.
