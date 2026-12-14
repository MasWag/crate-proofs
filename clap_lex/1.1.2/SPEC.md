# Observable contracts for clap_lex 1.1.2

These are proof targets for the release identified by `source.lock.json`.
Each successful contract requires termination of the generated function with
an outer Aeneas `Result.ok`, the specified Rust return value and the specified
final state. A Rust `None` or `Err` can be a successful outcome. Coverage
requires a separate checked theorem for the relevant body. In particular, a
proof about byte sequences alone leaves the correspondence to `OsStr` and
the safety of any unchecked conversions open.

## Arguments and cursors

View `RawArgs` as a finite list `A` of encoded arguments, with length `L`.
Write `A[i]?` for the optional zero-based element, absent exactly when
`i ≥ L`. Let `M = usize::MAX`. Allow every cursor position `0 ≤ i ≤ M`,
including positions reached by reading past the end or using a cursor from
another list. Arithmetic in the specification uses mathematical integers.
Only `insert` modifies the list.

| Operation | Result | Final cursor |
| --- | --- | --- |
| `cursor` | A fresh cursor | `0` |
| `peek_os`, `peek` | `A[i]?` | `i` |
| `next_os`, `next` | `A[i]?` | `min(M, i + 1)` |
| `is_end` | `i ≥ L` | `i` |
| `remaining`, for `i ≤ L` | An iterator yielding exactly `drop i A` in order | `L` immediately |
| `insert`, for `i ≤ L` | Unit, with list `take i A ++ B ++ drop i A` | `i` |

The parsed variants wrap each present argument in a `ParsedArg` with the
same bytes. For `new`, `From` and `insert`, let `B` be the sequence produced by
the supplied iterator after conversion to `OsString`. Construction yields
exactly `B`. These contracts require finite, successful iteration and
conversion, representable storage and successful allocation. `from_args`
additionally depends on the environment's argument sequence.

For a 64-bit target define `s(x) = x` for `x < 2^63` and `x - 2^64` otherwise.
Write `clamp(x) = min(L, max(0, x))`. The new cursor after `seek` is

* `clamp(u)` for `Start(u)`,
* `clamp(min(2^63 - 1, s(L) + d))` for `End(d)`,
* `clamp(min(2^63 - 1, s(i) + d))` for `Current(d)`.

The signed interpretation matters for large cursors. If both `L` and the
chosen base are at most `2^63 - 1`, relative seeks simply clamp the sum of
the base and signed displacement. For narrower words, conversion to `usize`
can truncate before the final minimum with `L`. For example, `Start(2^32)`
on a 32-bit target yields zero even for a nonempty list.

The bound for `remaining` and `insert` does not follow from `is_end`.
On an empty list, a single `next_os` returns `None` and moves the cursor
from zero to one. Both operations then use an out-of-bounds range and can
panic. In this example seeking to `End(0)` restores the position to zero.

## Encoded arguments and search

Use finite byte lists for platform-encoded arguments, including empty and
non-UTF-8 input where representable. A Rust string pattern denotes its UTF-8
bytes. Quoted literals below denote ASCII bytes. All indices and lengths in
this section count bytes. Write `++` for concatenation and `ε` for the empty
list. No lossy conversion is implicit.

For haystack `h` and needle `n`, a match is any pair `(p, r)` satisfying
`h = p ++ n ++ r`. If a match exists, its **first** occurrence is the unique
pair with minimum `|p|`. This also defines the result for overlapping matches.

* `starts_with` holds exactly when `h = n ++ r` for some `r`. In that case
  `strip_prefix` returns `Some(r)`, otherwise `None`.
* `contains` holds exactly when a match exists. For the first occurrence,
  `find` returns `Some(|p|)` and `split_once` returns `Some((p, r))`.
  Both return `None` in the absence of a match. An empty needle gives
  `Some(0)` and `Some((ε, h))`, respectively.
* `split` requires a nonempty needle and panics for an empty one. Its
  iterator starts with pending input `Some(h)`. On a first match it yields
  `p` and retains `Some(r)`, strictly decreasing the pending byte length.
  With no match it yields the entire pending input once, even if empty,
  and clears it. With no pending input it returns `None` forever. Joining
  the resulting fields with `n` reconstructs the original bytes.

Let `decode(x)` return `Ok(s)` when a Unicode scalar sequence `s` has UTF-8
encoding `x`, and `Err(x)` otherwise. `OsStrExt::try_str` uses the same
success criterion and returns the standard UTF-8 error on failure. Its
`valid_up_to` is the length of the longest well-formed UTF-8 prefix.

## Parsed arguments

For bytes `x`, `to_value_os` returns `x` and `to_value` returns `decode(x)`
regardless of the token class. `display` delegates to the platform's lossy
string conversion. The classifiers have these exact truth conditions.

| Predicate | Condition |
| --- | --- |
| `is_empty` | `x = ε` |
| `is_stdio` | `x = "-"` |
| `is_escape` | `x = "--"` |
| `is_long` | `x = "--" ++ t` for a nonempty `t` |
| `is_short` | `x = "-" ++ t` for a nonempty `t` whose first byte differs from `0x2D` |
| `is_negative_number` | `x = "-" ++ t` with `t` in the language below |

`to_long` returns `None` exactly when `is_long` is false. Otherwise, for the
first match of `"="` in `t`, the result is `Some((decode(p), Some(r)))`.
With no match the result is `Some((decode(t), None))`. Thus `--=` has both
an empty name and a present empty value. Only the name needs decoding.
`to_short` returns `Some` with initial short-flag input `t` exactly when
`is_short` holds, and `None` otherwise.

The private number heuristic recognizes the union of `ε` and the following
whole-input language over ASCII bytes.

```text
[0-9]+(\.[0-9]*)?([eE][0-9]+)?
```

For example, `1.` and `1.e2` qualify, while `.1`, `1e` and `1e-2` do not.
The empty case makes `-` satisfy both `is_stdio` and `is_negative_number`.
This specifies the release heuristic without assuming a numeric parser.

## Short flags

Factor the unconsumed argument into the UTF-8 encoding of a scalar list
`C` followed by bytes `R`, with the encoded prefix as long as possible.
`R` is empty or begins with the first decoding error and contains **all**
subsequent bytes. The fresh state uses the entire short-flag input.

* `next_flag` and `Iterator::next` yield `Some(Ok(c))` and remove the first
  scalar when `C` has head `c`. If only a nonempty `R` remains they yield
  `Some(Err(R))` once and clear it. On empty input they return `None`
  without changing the state.
* `advance_by(n)` returns `Ok(())` and removes exactly `n` scalars when
  `n ≤ |C|`, preserving `R`. Otherwise it returns `Err(|C|)` and empties
  both parts, consuming the invalid suffix if present. The error counts
  successful flags, even when a scalar occupies several bytes.
* `next_value_os` returns all unconsumed bytes in `Some` and empties both
  parts. Already empty input gives `None`.
* `is_empty` holds exactly when both parts are empty. `is_negative_number`
  holds exactly when `R` is empty and the encoding of `C` belongs to the
  number language, including the exhausted state.
