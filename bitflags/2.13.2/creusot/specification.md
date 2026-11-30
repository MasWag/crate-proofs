# Creusot contracts for declaration scans and iteration

These obligations extend the [bitflags 2.13.2 functional specification](../aeneas/profiles/default/specification.md). They describe intended behavior independently of the verification implementation. An obligation listed here requires its own evidence before it is reported as proved.

## Representation and declaration scans

A primitive word denotes the set of its one-bit positions, including the sign bit. Let D be a finite ordered declaration slice of length n. Entry j has effective name A(j), a sequence of Unicode scalars, and bit set S(j). Names can be duplicated or empty. Sets can overlap or be empty. A result flags value is observed through its exact raw bits.

| Entry point | Required result |
| --- | --- |
| Generic default `Flags::all` | A bit belongs to the result exactly when it belongs to S(j) for some j in D. |
| Generic default `Flags::all_named` | A bit belongs exactly when it belongs to S(j) for some j with nonempty A(j). |
| Generic default `Flags::from_name(q)` | Empty q gives None. Otherwise return S(k) for the least k whose A(k) equals q, or None if no such k exists. Equality preserves case and compares the complete string. |
| `Flag::is_named` and `is_unnamed` | Return whether the effective name is nonempty or empty, respectively. |

The generic equations require truthful bit observation and retention and the specified meanings of dynamically dispatched operations. In particular, the release starts `all` from `Bits::EMPTY` but starts `all_named` from `Self::empty().bits()`. A legal override of `empty` need not supply zero. Iteration uses `contains`, `intersects`, `remove` and `is_empty` through the flags dictionary. A concrete reduction to primitive words must identify the backing type, separately check the representation operations and identify any omitted dispatch. The generated inherent name lookup has a separate implementation and the [empty rename counterexample](../verification/findings/BITFLAGS-002.md).

## Iterator state and individual calls

Let (D,i,X,R) describe the named iterator before a call. The prefix of length i has already been examined, X is the immutable source, and R is the current remaining word. Require 0 ≤ i ≤ n. Normal construction uses the associated declarations, i = 0 and R = X. Public hidden construction uses the supplied D, X and R with i = 0. Every pair of words X and R is admissible.

An eligible position j satisfies i ≤ j < n, A(j) nonempty, S(j) ⊆ X and S(j) ∩ R nonempty. The entire named step preserves D and X and terminates.

* If an eligible position exists, take the least such k. Return Some((A(k), S(k))), advance i to k + 1 and set R to R ∖ S(k). The returned value includes bits already covered by previous outputs.
* Otherwise return None and preserve R. When R is empty, the release leaves i unchanged. When R is nonempty, the scan advances i to n. Each subsequent call again returns None.
* The `remaining` accessor observes the current R.

The values iterator starts with the same inner state and done = false under either constructor. Each call takes one named step. On Some it returns the full selected value and preserves done. On None it sets done to true. If done was false and the remaining R is nonempty, the result is Some(R), otherwise it is None. The inner remaining value survives this last emission. Repeated calls after None return None. These observations require both a terminating body and an exact post-state.

For `iter_defined_names`, take all nonempty declarations in order, projecting each to (A(j), S(j)). For `iter_equal_names`, retain the names of those pairs whose full bit pattern equals the query. Both preserve aliases, duplicates and zero-valued named declarations. The latter calls the dispatched `iter_defined_names` constructor.

## Finite sequences and consumers

Starting from the supplied cursor, process each successive declaration once. Record its index exactly when it is eligible under the current remaining set, then remove its bits. After each emitted prefix with union C, the remaining set equals the initial remaining set R₀ ∖ C. This independently defines the complete indices, order, values and residual for a finite observation. A checked bridge from the first-hit contract must show that all skipped declarations are ineligible and that the suffix begins at the new cursor. The scan variant is n − i. At most n − i named emissions and one final value emission are possible from the initial cursor.

Under normal construction C ⊆ X and R₀ = X, so the value sequence has union X, including unknown bits. With arbitrary hidden arguments the union is C ∪ (R₀ ∖ C), which need not equal X. For instance, an empty slice with X empty and R₀ nonempty emits R₀ once. A checked iteration law relates initial state, produced sequence and final state. `Extend` over a finite input must return the union of the original word and the input values. `FromIterator` must return their union starting at zero. A finite-slice fold or a custom consumer needs an explicit mapping to its corresponding release trait entry point before it can cover that API.

## Text boundary

Parsing operates on the whole string. Whole-input Unicode trimming recognizes the empty result before tokenization. Otherwise split the original input at every literal vertical bar, preserving empty segments, and trim each token. Consume tokens left to right and stop at the first error. An empty token produces EmptyFlag. A lowercase 0x prefix selects primitive radix-16 parsing of the suffix, preserving its sign and range rules. Failure gives InvalidHexFlag. Strict mode immediately rejects that prefix with InvalidHexFlag. Other tokens use exact name lookup and give InvalidNamedFlag on failure. Successful parsing returns the union of the token values. Truncation intersects this successful result with the all-mask. For builds carrying error text, the payload for bad hex is its suffix, for strict hex it is the fixed message, and for an unknown name it is the trimmed token.

The pinned creusot-std 0.14.0 source provides scalar-sequence views for str and a model of str::split_at at valid byte boundaries. The shipped std/string.rs contracts do not supply Unicode trimming, split(char) token production, or prefix stripping. Primitive radix conversion additionally requires an exact signed/unsigned magnitude and overflow model. A proof over tokens or preclassified values needs checked connections to these operations before it supports a whole-string claim. Formatter guarantees and unsigned-example roundtrips remain distinct from parsing. The [signed residual counterexample](../verification/findings/BITFLAGS-001.md) rules out unconditional signed roundtrip.

### Scalar-sequence contract for the strict parser

For the pinned nightly-2026-08-03 Rust core library, `str::trim` calls `trim_matches(char::is_whitespace)`. Its scalar whitespace set W consists of U+0009–000D, U+0020, U+0085, U+00A0, U+1680, U+2000–200A, U+2028–2029, U+202F, U+205F and U+3000. This list follows the ASCII match in `core/src/char/methods.rs` and the White_Space lookup in `core/src/unicode/unicode_data.rs`.

For an input scalar sequence s, the trimmed sequence is s[l..r] with 0 ≤ l ≤ r ≤ |s|. Every position outside [l,r) belongs to W. If l < r then both s[l] and s[r−1] lie outside W. These conditions uniquely determine the returned sequence even when all positions are whitespace.

To specify splitting, let p₁ < … < pₘ be *all* indices at which s equals U+007C. Add sentinels p₀ = −1 and pₘ₊₁ = |s|. Raw token h is s[pₕ+1..pₕ₊₁] for 0 ≤ h ≤ m, with the upper endpoint excluded. In particular, empty input has one empty raw token, and trailing, leading or adjacent delimiters each preserve their empty segment. The initial whole-input trim takes precedence over this token rule.

For a token h, set t = trim(raw token h). Classify t in order. An empty sequence gives EmptyFlag. A sequence of at least two scalars beginning U+0030, U+0078 gives InvalidHexFlag in strict mode. Otherwise the least declaration index whose effective name equals t supplies its bit set. If no such index exists, classify t as InvalidNamedFlag. A strict parse error at h requires every earlier token to classify successfully. Success requires every token to succeed and, for every bit b, the result contains b exactly when at least one token's selected declaration contains b. When the whole-input trim is empty, success returns the empty set directly.

An alternative mechanization may characterize tokenization by a nonempty sequence of bar-free segments whose intercalation with U+007C recovers s. One-step models can instead choose the least bar in the unconsumed suffix, or the complete suffix when no bar remains. Both characterizations preserve delimiter multiplicity. An explicit end marker distinguishes a pending last empty segment from completed token consumption.

## Evidence interpretation

Identify the release file and entry point, adapted executable body, backing representation, external contracts, prover roots and termination obligations for each result. A native comparison observes only its tested inputs. A proof over a reduced representation describes that representation until a checked refinement connects it to the release. Separately identify a checked bridge from the mechanized postconditions to these set, sequence or string specifications wherever their representations differ.
