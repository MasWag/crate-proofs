# bitflags 2.13.2 functional specification

The concrete target uses the release's default features plus `example_generated` on `aarch64-apple-darwin`. Its subject is the release's `example_generated::Flags`. Its public type wraps a `u32` and its active declaration list, in order, is A = 1, B = 2, C = 4, ABC = 7. The release expands its own internal macros for this example. Each concrete contract ranges over all 2³² raw inputs for each operand, including values produced by `from_bits_retain`. A theorem about this declaration covers only the generated functions identified in its statement. Macro expansion on arbitrary user declarations, rustc constant evaluation and conditional compilation require separate evidence.

## Mathematical observations

For a primitive word of width w, identify its bit pattern with a subset of U = {0, …, w−1}, including the sign bit for signed types. Let D be the ordered list of active declarations with effective names and bit sets. Let K be the union of all declaration sets and N the union over declarations with nonempty names. For the release example, K = N = {0,1,2}. The mathematical operations below apply even if declarations overlap, have zero value or specify only multi-bit flags. The generic specification presumes that the concrete representation faithfully encodes primitive words. Arbitrary external implementations of the open `Flags` trait can override its methods. The generic default-body contracts use a dictionary with exact word read/retain and primitive operations. They assume the dispatch behavior of any overridden methods they call. In mask-dependent contracts, identifying the supplied mask with the union of active declarations requires a separate proof of the dictionary's mask computation.

A functional contract requires that evaluating the extracted release function succeeds in the Aeneas computation and that the returned observation equals the mathematical result. An API-level `None` or `Err` is itself a successful translation-level result. For mutable receivers, observe the word after the mutation. For borrowed access, observe the referenced value and, when proving mutable access, the value after writing back. For iteration, observe emission order, residual bits and termination.

| Operations | Required observation for words X and Y |
| --- | --- |
| `empty`, `all`, `all_named` | ∅, K, N respectively |
| `bits`, `from_bits_retain` | Preserve every bit of X |
| `known_bits`, `unknown_bits`, `contains_unknown_bits` | X ∩ K, X ∖ K, and whether X ∖ K is nonempty |
| `from_bits` | Some(X) exactly when X ⊆ K, otherwise None |
| `from_bits_truncate`, `truncate` | X ∩ K |
| `is_empty`, `is_all` | X = ∅ and K ⊆ X respectively |
| `contains`, `intersects` | Y ⊆ X and X ∩ Y ≠ ∅ respectively |
| `union`, `intersection`, `difference`, `symmetric_difference` | X ∪ Y, X ∩ Y, X ∖ Y, and the elements in exactly one of X and Y |
| `complement` | K ∖ X |
| `insert`, `remove`, `toggle`, `set`, `clear` | Union, difference, symmetric difference, union when true or difference when false, and ∅ |
| Bitwise operators and assignments | `\|`, `&`, `-`, `^` and `!` give union, intersection, difference, symmetric difference and complement. Compound assignments update the receiver to the respective binary result. |
| `extend`, `from_iter` | Union of a finite input sequence with the initial set or ∅ respectively |
| `Flag::new/name/value/is_named/is_unnamed` | Preserve the name/value pair. Classify it by whether the effective name is nonempty. |
| `from_name` | First declaration with the queried nonempty, case-sensitive effective name, otherwise None. The generated API documents None for an empty query. |

An unnamed mask can make every bit known. A word containing only one constituent bit of a declared two-bit flag may pass `from_bits` while containing no nonzero named flag. Removing an unknown bit uses full-width difference. Applying complement twice projects onto K.

## Iteration

For input X, choose a subsequence of D by visiting declarations in order. Choose (name, S) exactly when the name is nonempty, S ⊆ X, and S contains at least one position outside the union C of previously chosen sets. Initially C = ∅. This rule resolves aliases by declaration order, permits partial overlap between outputs and excludes zero-valued flags. It specifies the following distinct contracts.

- `iter_names` emits the chosen pairs. After any prefix has been emitted, `remaining` is X ∖ C.
- `iter` and `IntoIterator` emit the chosen values followed by X ∖ C once if nonempty. Taking their union recovers X for every raw word. For the release example the named subsequence is the set bits among A, B and C in that order. ABC contributes no fresh bit.
- `iter_defined_names` emits all declarations with nonempty names in declaration order, including zero flags and aliases. `iter_equal_names` selects their names for exactly equal bit patterns. Both preserve duplicates.
- On standard iterator construction, consecutive calls after exhaustion always return None. Public hidden iterator constructors accept an independent declaration slice, source and remaining value. With such a constructor the selection tests use its supplied source and initial remaining set. Full reconstruction of the source requires starting with remaining equal to source.

## Text

After Rust Unicode whitespace trimming, empty input denotes ∅. Otherwise split on each literal vertical bar and trim each token. An empty token produces the empty-flag error. In normal mode a token starting with lowercase `0x` uses primitive radix-16 conversion of the suffix, with range and sign rules of the backing integer. Other tokens require exact lookup. The result is the union of all token values or the first error. Truncating mode intersects the successful result with K. Strict mode rejects every token with the hex prefix. Invalid hex, unrecognized name and empty token are distinct error classes.

Given a writer that accepts all writes, serialize the chosen names in order separated by ` | `. Normal mode appends a nonempty residual as lowercase `0x` hexadecimal with the same separator. Truncating mode applies this procedure to X ∩ K. Strict mode emits only names. An empty list with zero residual writes the empty string. A failing writer may accept a prefix before returning a formatting error.

For the unsigned release example, full text roundtrip should recover X, truncating roundtrip X ∩ K, and strict roundtrip the union of chosen sets. Generalizing requires compatible lexical names and values: delimiters, surrounding whitespace, a leading hex prefix or duplicate effective names can change parsing. Signed hexadecimal output for a residual containing the sign bit also needs separate treatment. For example, the word −128 for `i8` can serialize to `0x80`, which exceeds the positive parse range of `i8`.

## Coverage and trust

The tables and iterator/text contracts specify obligations. The theorem inventory, public mappings and run results determine which obligations have passed. Distinguish an extraction or elaboration failure observed in a selected run from an unattempted operation. In particular, a proven bitwise method does not establish a sequence, parser, writer or macro contract.

Coverage must distinguish the release example's inherent facade, underlying internal methods, inherited `Flags` defaults, operator and iterator trait entries, and any test fixture. For `bitflags_match!`, equality selects the first matching expression arm, or the fallback. Evaluation count of an effectful scrutinee is a separate observable. Other surface includes numeric formatting, Debug/Display/FromStr, primitive conversions and mutable access on internal representations, configuration and rename processing, and feature-specific Serde, arbitrary and bytemuck implementations. None inherits a theorem solely from calling a covered method.

The trusted translation chain includes rustc macro expansion and target layout, Charon extraction, Aeneas translation and its selected library models, and Lean's kernel. Every external model used on an audited dependency path must have the observed operation's semantics, including bounds and failure behavior. Standard-library string parsing, formatter callbacks, iterator adapters and feature-specific dependencies are separate model boundaries. Native comparisons and regression checks supply execution evidence only.
