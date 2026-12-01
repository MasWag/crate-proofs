# Functional specification for heck 0.5.0

These are proof obligations for the release. The definitions below operate on Unicode scalar sequences. A proof of the Rust code must relate those sequences to valid UTF-8 byte slices and prove all slice endpoints lie on scalar boundaries. The Unicode predicates and full scalar case mappings refer to the tables in the pinned extraction Rust standard library. Both pinned compilers report Unicode 17.0.0 via `char::UNICODE_VERSION` (native Rust 1.94.1 and extraction nightly-2026-09-17). A proof that abstracts these primitives must state and discharge its correspondence obligations.

## Words

Partition the input into maximal nonempty runs of scalars satisfying Rust's `char::is_alphanumeric`. Within each run, consider each uppercase scalar U and find the nearest earlier scalar in the same run satisfying `is_lowercase` or `is_uppercase`. Cut immediately before U if and only if either condition holds.

1. The earlier scalar exists and is lowercase.
2. The earlier scalar exists and is uppercase, and the scalar immediately following U is lowercase.

Here uppercase and lowercase mean Rust's scalar predicates. They need not exhaust alphabetic text. The words are the resulting nonempty slices in input order. For example, `abc123DEf456` yields `abc123|D|Ef456`, and `99Bottles` yields one word. Empty and separator-only inputs yield no words. The partition is a predicate on positions in the original run, independent of iterator state or byte-index updates.

The private `transform` must visit exactly those slices in order, invoking the boundary callback once between successive words, including across runs. It returns success after the last successful callback, or the first callback error immediately. Effects of earlier callbacks and the failing callback are retained. Quantification over supplied callbacks requires their termination and tracks their effects.

## Word mappings

* **Lower** concatenates each scalar's complete `char::to_lowercase` sequence, substituting U+03C2 (ς) for U+03A3 (Σ) when that input scalar is last in the word.
* **Upper** concatenates each scalar's complete `char::to_uppercase` sequence.
* **Capitalized** maps the first scalar with Upper and appends Lower of the remaining suffix. All three maps send an empty sequence to the empty sequence.

For example, Upper of ß yields SS, and Lower of İ yields i followed by U+0307. Output scalar and byte lengths can differ from input lengths. The final-sigma rule is specific to this release. It produces ς for a one-scalar word Σ. Rust string lowercasing uses contextual casing and yields σ for that input. The crate promises Unicode awareness and its tests demonstrate final sigma in a longer word. They do not specify Unicode Default Case Conversion for every context.

## Public coverage ledger and target contracts

The target string for each row is the concatenation of the indicated mapped words, separated by the indicated literal. A sequence of zero words produces the empty string.

| Owned method on `str` | Display wrapper | First word | Later words | Separator |
| --- | --- | --- | --- | --- |
| `to_upper_camel_case` | `AsUpperCamelCase` | Capitalized | Capitalized | empty |
| `to_lower_camel_case` | `AsLowerCamelCase` | Lower | Capitalized | empty |
| `to_snake_case` | `AsSnakeCase` | Lower | Lower | underscore |
| `to_kebab_case` | `AsKebabCase` | Lower | Lower | hyphen-minus |
| `to_shouty_snake_case` | `AsShoutySnakeCase` | Upper | Upper | underscore |
| `to_title_case` | `AsTitleCase` | Capitalized | Capitalized | space |
| `to_shouty_kebab_case` | `AsShoutyKebabCase` | Upper | Upper | hyphen-minus |
| `to_train_case` | `AsTrainCase` | Capitalized | Capitalized | hyphen-minus |

For each owned method on a valid `str`, require that the generated body returns successfully with an owned string whose UTF-8 decoding equals the target. This requires sufficient allocation capacity and resources for the actual allocation path, including representable output size. It makes no claim about process behavior under allocator exhaustion. For each wrapper with a terminating `AsRef<str>` implementation, use the string returned by that call. With a successful writer the body must return `Ok(())` and append precisely the target to its existing contents, including for formatting flags such as width and precision. On a writer error require immediate propagation and no later writes. Partial writes by the failing writer are observable according to the writer's own behavior. An outer successful Aeneas result containing Rust's `fmt::Error` represents this specified error path.

The three additional owned methods delegate to the corresponding primary trait implementation, even on third-party implementors. They are `ToPascalCase::to_pascal_case`, `ToSnekCase::to_snek_case`, and `ToShoutySnekCase::TO_SHOUTY_SNEK_CASE`. Require equality of observations with the delegated call. The three display aliases `AsPascalCase`, `AsSnekCase`, and `AsShoutySnekCase` denote their primary wrapper types.

## Release correspondence and documentation

The crate's first prose boundary rule places a boundary before an uppercase scalar followed by lowercase letters. Taken literally, that gives `1|Ab` for `1Ab`; the release partition gives `1Ab`. Conversely `aB` splits even though B has no following lowercase scalar. The rule above targets release behavior. Proving it leaves the prose discrepancy visible. No normalization, grapheme-cluster segmentation, or locale-specific casing is assumed.

A verified component must identify the generated Rust body and its closure over dependencies. A proof of a refactored body needs a separate release-equivalence argument. Native examples and the specification alone do not close any row.

## Classification-level Lean model

`HeckSpec.isBoundary` defines cuts using the full run prefix and the immediate right context. `HeckSpec.nextBoundary_spec` proves that restarting a scan at zero or at an actual cut returns the first strictly later cut or the run end. `HeckSpec.IsWordPartition` requires adjacent, nonempty, bounded spans with all and only the interior cuts specified above. `HeckSpec.SpanChain.unique` proves uniqueness of that partition. These theorems use scalar indices within a single alphanumeric run. Relating them to UTF-8 byte offsets, separation into runs, callbacks, and the eight maps remains a distinct obligation.

For a class list derived from Rust, the intended encoding is 0 for neither case, 1 for lowercase and 2 for uppercase. The two predicates must be disjoint for this three-way encoding to preserve both individual observations. Separate native enumeration of all 1,112,064 scalar values on each pinned compiler found zero overlaps. This exhaustive executable observation is outside the Lean proof.
