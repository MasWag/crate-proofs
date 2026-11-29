# Creusot contracts for heck 0.5.0

The target is the eight conversion families, their shared segmentation and Unicode mapping, and their observable output. This file states obligations. The [release specification](../specification.md) fixes each public method, wrapper, separator, word mapping, and delegation alias. For a new compiler, identify its Unicode tables separately from those of the Aeneas/native baseline.

## From a valid string to words

Let the input's scalar sequence be S. For each maximal interval of alphanumeric scalars, use the original interval's full prefix to determine cuts. Position j is an interior cut precisely when its scalar is uppercase and either the nearest earlier cased scalar is lowercase, or the nearest earlier cased scalar is uppercase and the immediate successor is lowercase. An empty prefix has no earlier cased scalar. All predicates here are the pinned Rust scalar predicates. In a three-way encoding, disjointness of lowercase and uppercase must be justified for that toolchain.

The output spans must cover exactly the alphanumeric scalars in original order. Each is nonempty, lies inside one maximal interval, has both endpoints at required boundaries, and contains no interior required boundary. No empty intervals are emitted. A separate bridge is required from each scalar position i to the UTF-8 byte length of S before i. This yields an in-bounds scalar boundary and determines the exact content of each Rust slice. A scalar partition by itself does not establish safe slicing of the original string.

For the release's generic transform, the specified sequence of callback requests is word(w₀), boundary, word(w₁), and so on for the exact slices. An empty sequence sends no requests. For terminating callbacks, transform terminates. It returns success after the entire sequence succeeds. If any request fails, the result is its error, the request sequence ends at that failure, and the failing callback's effects are retained. The unit result of a successful callback does not characterize its effects. For generic callbacks the contract concerns their arguments, order and returned result.

## Exact Unicode word output

Use scalar sequences, allowing one-to-many mappings. Let U(c) and L(c) be the ordered contents of the pinned Rust scalar uppercase and lowercase mappings. For a word w of n scalars, define every output block by its original position j.

| Word policy | Output block at j |
| --- | --- |
| Upper | U(w[j]) |
| Lower | [ς] when w[j] = Σ and j + 1 = n, otherwise L(w[j]) |
| Capitalized | U(w[0]) for j = 0, otherwise the Lower block at j |

A word's output is the exact concatenation of these blocks in increasing j. This preserves expansions such as ß → SS and İ → i followed by U+0307. An empty word yields an empty output. The final-sigma condition is based on the input word's final position even when other mappings expand. Capitalizing the one-scalar word Σ produces Σ. A model that lowercases the whole string with Rust's contextual string mapping gives different answers.

For whole conversions, concatenate the mapped words, inserting exactly one separator between them. Snake/kebab use Lower throughout and underscore/hyphen. Shouty snake/kebab use Upper throughout with the same respective separators. Title/train use Capitalized throughout and space/hyphen. Upper camel uses Capitalized throughout with no separator. Lower camel uses Lower for the first word and Capitalized thereafter, with no separator. Decode the owned result as a complete ordered scalar sequence and require equality to this expression, including for empty input. Any total-success claim must identify the modeled allocation/representability domain and establish termination. Merely establishing a condition on a successful result leaves existence and progress open.

For Display, a terminating successful writer appends exactly these contents to its initial contents. A failing writer may partially consume the failing call. Do not assume rollback. Exact write-request *granularity* is a further observation whenever it affects a fallible sink. Tests or proofs of successful text alone do not determine that granularity. The three Display re-exports denote existing wrapper types. User-supplied AsRef and base trait behavior require explicit observational preconditions or a relative contract.

## Model boundaries and checked bridges

1. For `str` iterators, relate produced items to the original scalar sequence with exact order, exhaustion, and UTF-8 offsets. For splitting by a predicate, relate the iterator's segments to the complete ordered list of runs, allowing empty split components. For peek, relate the observed item to the head of the remaining sequence without consuming it. Uninterpreted iterator production permits vacuous downstream statements.
2. For Unicode casing, an externally supplied table may parameterize a checked contract. Model precisely the individual standard-library observations used: classification of one scalar and the entire ordered expansion of one scalar. Prove the crate's mapping algorithm by composition. Identifying supplied mappings as the pinned standard-library tables remains a separate obligation. No assumed specification of a heck function can establish its own body.
3. For output, distinguish the exact requested pieces, successfully emitted scalar/byte contents, and any partially consumed failing request. An instrumented sink can give a checked sequence model for the first two in its own domain. Relating a Rust Formatter to that sink requires its own model, including failure behavior and formatting options. In creusot-std 0.14.0 the `Formatter::write_str` declaration alone has no output postcondition.
4. For an adjusted Rust body, maintain source correspondence, public runtime reachability, and equivalence of the proposed contracts to the release contract as independent claims. A proof over supplied chunks, preclassified runs, or a modeled sink must state those inputs. Pure helper theorems cannot be counted as release API proofs.

A first-cut helper has a useful compositional contract when it establishes progress, exact minimality and run-end termination. For case mapping, a useful loop invariant identifies the exact concatenation of the original input's blocks before its current index. Use the final index of the original word for the Lower test. Updating the output with a complete ordered block must preserve that invariant, including empty input, expansions and errors. To build complete converted text, maintain the exact output for all words already processed and which word is first. These observations also apply to a checked formulation over abstract scalar classes and supplied mappings, provided the abstraction boundary is recorded.
