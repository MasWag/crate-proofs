# Alignment contracts for diff 0.1.13

These are design targets for the Creusot 0.14.0 workspace. Each implementation
claim requires its own checked contracts and coverage evidence. The
[release](../source.lock.json) and the [Aeneas helper proofs](../aeneas/profiles/default/results.md)
are separate from this workspace.

## Comparison and trimming

Let L and R be token sequences of lengths a and b. Use natural numbers,
zero-based indices and half-open ranges. Fix a Boolean relation E(x,y)
between positions in L and R. Each comparison must return that bit without
panic or observable mutation. A contract using equality of deep models
requires the executed comparison to agree with that equality. This restricts
the domain of the release's generic PartialEq.

Take p as the greatest length up to min(a,b) such that E(k,k) holds for
every k < p. Then take s as the greatest length up to min(a,b) − p such
that E(a−1−k,b−1−k) holds for every k < s. In each scan, maximality
requires a false comparison at the next position unless a side is exhausted.
The suffix cannot reuse any prefix element. The middle lengths are
m = a − p − s and n = b − p − s.

## Score table

The table D covers all prefix lengths 0 through m and 0 through n.
Both borders are zero. For each i < m and j < n require

```
D(i+1,j+1) = D(i,j) + 1                     if E(p+i,p+j)
           = max(D(i,j+1), D(i+1,j))        otherwise
0 <= D(i,j) <= min(i,j)                     at every cell including borders
```

Flat storage has exactly (m+1)(n+1) entries with offset i(n+1)+j.
A read returns that cell. The release replaces a cell in a preallocated
table. The fork appends the next cell in row-major order. Each fill must
use the actual predecessor values and preserve all completed equations. A complete fill establishes the equations
over the entire rectangle, including cases with no interior.

Require both dimensions and their product to fit usize. On a 64-bit target
this implies min(m,n) < 2³² − 1, since otherwise the product is at least
2⁶⁴. Thus the score bound makes each mathematical score representable in
the release's u32 and in usize. Changing the storage type still affects
allocation size. The domain assumes representable vector lengths, valid
allocation layouts and successful allocation, including output growth.
A sufficient bound for the ordinary output length is a+b. Oversized tables
are outside the success contract. See [DIFF-001](../verification/findings/DIFF-001.md).

## Exact fragment order

Define F(i,j) in forward order. Select the first applicable row and append
the indicated fragment to the predecessor's sequence. Payloads below are
indices into the original inputs.

| Condition | Predecessor | Fragment |
| --- | --- | --- |
| j > 0 and (i = 0 or D(i,j) = D(i,j−1)) | F(i,j−1) | Right(p+j−1) |
| i > 0 and (j = 0 or D(i,j) = D(i−1,j)) | F(i−1,j) | Left(p+i−1) |
| i > 0 and j > 0 | F(i−1,j−1) | Both(p+i−1,p+j−1) |
| i = j = 0 | empty | none |

The cursor sum decreases on every move. West wins ties during traceback,
even when the endpoint tokens match. For two unequal singleton inputs
the forward order is Left then Right. Reverse only the backward middle
fragments. The complete sequence consists of Both(k,k) for k < p,
then F(m,n), then Both(a−s+k,b−s+k) for k < s, each run in increasing order.

The left projection keeps Left and the first field of Both. The right
projection keeps Right and the second field of Both. For F(i,j) these
must enumerate [p,p+i) and [p,p+j) respectively, with every Both satisfying
E and exactly D(i,j) pairs. The complete projections enumerate [0,a) and
[0,b), with p + D(m,n) + s pairs. Optimality additionally requires that
every competing sequence with those projections and legal pairs has at
most that many pairs. For equality this is the longest common subsequence
criterion. A proof of the recurrence alone leaves the optimality argument
and its connection to the returned sequence to be checked.

## Public observations

- `slice` maps each index to the corresponding borrowed element on its own
  side. A value projection alone cannot establish reference identity when
  equal elements occur more than once.
- `chars` tokenizes into Unicode scalar values and copies the selected
  values. Projecting each side and concatenating reconstructs that string.
- `lines` first uses Rust line tokens. Each LF ends a line and removes
  one immediately preceding CR if present. A nonempty unterminated tail
  remains intact. Empty input yields no tokens. After the ordinary diff,
  append one Both of empty end slices if both inputs end in LF, one Left
  or Right of the corresponding empty end slice if only that side ends in
  LF, and nothing otherwise. Preserve all earlier fragments. Joining each
  projection with LF reconstructs that side with CRLF normalized to LF.
  The score criterion applies before this append. For example, comparing
  `"\n"` with `"\n\nx"` pairs one ordinary empty line and appends Left,
  although treating the marker as an ordinary token could pair two.

A proof over supplied tokens or final-byte flags still needs a checked
connection to string splitting, byte observation and result construction
to cover the public string bodies. Finite release comparisons and agreement
between mathematical definitions do not prove equivalence of Rust bodies.
