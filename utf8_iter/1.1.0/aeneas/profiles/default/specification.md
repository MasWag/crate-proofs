# UTF-8 iterator contracts for 1.1.0

These are the specification targets for the release library (no Cargo features).
The audited theorem inventory and results determine which targets have proofs.

## Decoding arbitrary bytes

Number bytes from zero. A valid word belongs to exactly one of the following
rows. Each range is inclusive and hexadecimal. T stands for 80–BF.

| Width | Allowed byte sequence |
| --- | --- |
| 1 | 00–7F |
| 2 | C2–DF T |
| 3 | E0 A0–BF T, E1–EC T T, ED 80–9F T, EE–EF T T |
| 4 | F0 90–BF T T, F1–F3 T T T, F4 80–8F T T |

Its scalar value is the ASCII byte at width one. At larger widths begin with
the first byte modulo 32, 16, or 8 respectively, then replace the accumulator
by 64 times itself plus the next byte modulo 64 for each continuation. This
excludes overlong forms, surrogates and values above U+10FFFF.

Partition the input from the left. When a valid word starts at the current
position, emit a valid token containing its bytes and scalar. Otherwise choose
the longest available prefix at that position that could be extended to a
valid word. Emit one error token consuming that prefix, or consume just the
first byte when there is no nonempty such prefix. Stop at end of input.
Each token records its original half-open byte interval. This includes a
truncated final sequence, preserves the byte that interrupts an eligible
prefix, and processes EF BB BF as U+FEFF even at byte zero. The encoding
standard's underlying UTF-8 decoder defines the error boundaries. [WHATWG
Encoding Standard](https://encoding.spec.whatwg.org/#utf-8-decoder)

For example F0 90 80 41 yields an error spanning [0,3) and U+0041 at
[3,4). ED A0 80 yields three errors. EF BF BD is a valid U+FFFD token.

## Iterator observations

For every Rust-representable input and any sequence of front and back steps,
the pending tokens form a contiguous interval of the original partition.
Initially the interval contains every token. A successful front step removes
the first token and a successful back step removes the last token. Empty steps
return None and preserve the state. Bytes exposed by as_slice/as_str are
exactly the bytes between the current front and back boundaries, including
an empty slice when they meet. offset is the current front boundary, even
after exhaustion from the back. Index-producing steps return the selected
token's original starting byte index. The front and back byte bounds satisfy
0 ≤ front ≤ back ≤ original length ≤ usize::MAX, so these index expressions
are representable. A str additionally requires that every token is valid.

A total-success step theorem must identify returned item, remaining bytes and
relevant index/state in the successful Aeneas result for all inputs covered by
its premises. A counted or sampled agreement checks only its reported inputs.

| Release surface | Intended observation |
| --- | --- |
| Utf8CharsWithHandler next/next_back | Forward/reverse selection of the same partition, including malformed bytes, with correct typed payload or error dispatch. Includes both fast and fallback paths. |
| CharsWithHandler next/next_back | Same stepping contract on well-formed input. Unsafe sequence construction must preserve payload validity and UTF-8 boundaries. |
| CharsWithHandler next_with_minimum_lead | Skip entire valid words until the first starting byte ≥ the supplied multi-byte lead. Dispatch only that word and consume through its end. If none qualifies, exhaust and return None. |
| Utf8CharIndicesWithHandler and CharIndicesWithHandler | As above with original byte indices, offset, as_slice/as_str and handler. |
| Utf8Chars, Utf8CharIndices, Utf8CharsEx::chars/char_indices | Valid scalar or U+FFFD, with indices when requested. |
| ErrorReportingUtf8Chars and ErrorReportingUtf8CharIndices | Ok(scalar) for valid tokens including an encoded U+FFFD, Err(Utf8CharsError) for each error token. |
| Constructors, DefaultHandler::new/default, handler, as_slice/as_str, offset, Clone | Establish initial boundaries or expose current state. Cloning preserves pending bytes and front offset and uses the handler's clone semantics. |
| count, last, size_hint, FusedIterator | Count is pending token count. For an effect-free handler last returns the final mapped token if present. For n remaining bytes the size hint is (ceil(n/4), Some(n)). Exhaustion persists in both directions. |
| Utf8Handler and implementations | Width-specific callbacks receive the exact validated original bytes. The supplied error default delegates to three_byte with EF BF BD. DefaultHandler maps errors to U+FFFD, ErrorReportingHandler maps them to Err. |

For generic handlers, specify a callback as a transition from observable
handler state and typed input to result and new state. Each nonempty step
dispatches once at the iterator boundary, each empty step dispatches zero
times. Total success requires successful termination of the selected handler.
The release expects handlers to avoid state mutation. Rust permits interior
mutability and panics, so repeated mapping of a token can be observable.
The success contract makes no claim about a state resumed after unwinding.
The optimized last uses one back step and need only call the handler on the
last item. Valid-string count may avoid callbacks entirely. Pure-output and
state-transition contracts therefore have different hypotheses.

## Correspondence obligations

A theorem about a selected release body covers its stated input domain only.
The utf_types validators, prepared prefixes, sequence constructors, to_char,
slice splits, Rust str validity, indices and borrow/update translations each
require checked bodies or a stated model correspondence for the observations
used. If extraction uses adapted Rust, distinguish proof of the adapted body
from equivalence to the release. A specification executable in Lean alone
establishes no Rust behavior. Finite differential tests and extraction
diagnostics are separate evidence.

## Selection and proof boundaries

The core extraction selects the two generic byte-slice Iterator bodies
and follows dependencies into their fast paths, fallbacks and utf_types
validators. Additional selected APIs and acceptance status are listed in the
profile results and theorem inventory. The slice-split and byte-enum adaptations have separate release
correspondence obligations. The validator payload observation is an equality
for each typed field's generated to_u8 result in byte order. This observation
lets a successful pure handler interpret the exact original bytes. It does not
establish that a concrete implementation of to_char calculates the specified
scalar, or that two calls with interior side effects have the same trace.

The release surface groups have the following additional obligations. Each
requires its own result in the profile coverage inventory.

| Group | Reason for separate coverage |
| --- | --- |
| Valid-str generic and indexed iterators, including next_with_minimum_lead | Separate str implementation with unchecked byte reads and UTF-8 invariants. |
| Generic byte index iterator and both named index wrappers | Index arithmetic, front_offset updates, and delegation require proofs composed with the generic decoder steps. |
| Named replacement and error-reporting iterators | Concrete callbacks convert validated words to char and wrappers delegate to the decoder. Both layers need checked composition. |
| DefaultHandler, Utf8Handler's provided error, and ErrorReportingHandler | A pure successful callback interpretation is a parameter of the generic step contract. The concrete callback bodies, including replacement delegation, require instantiation. |
| Constructors, Utf8CharsEx, handler/offset/as_slice/as_str, clones | These entry points establish or observe state. Selection of a step body does not verify calls to them. |
| count, last, size_hint, FusedIterator | Global observations, optimizations and marker implementations require distinct API contracts. |
| Utf8CharsError, Debug/Display/Error and derived traits | Formatting, comparisons, copying and hashing are outside the decoder's functional observations. |

The independent Lean model proves bounds and reconstruction of the forward
partition, equivalence of the four-byte reverse classifier to its final token,
and preservation of the original token prefix after a reverse removal.
These lemmas apply to every byte list. A claim about a Rust-generated step
additionally requires that its validators satisfy the standard UTF-8 predicates
and that its decision, returned output and remaining slice match the model.

In the derived source, split_first and split_last use the slice length, guarded
indexing, and subslicing. The fallback spells out the None early return. The
generated split contracts identify the element and the ordered contents of the
remainder. They observe byte values, not pointer identity. The independent
utf_types adaptation replaces its shared byte-to-enum transmute with explicit
matches generated from seven release enum discriminant lists; invalid values
take a panic arm. Agreement with the release constructor requires its valid
discriminant precondition. Proving the classified constructor calls succeed
ensures those specific calls avoid that arm. Correspondence to the release
transmute and standard-library split operations remains a source-level argument.

Two additional changes affect the expanded byte-slice API selection. The
constructors use the parameter name initial_handler for the original handler
argument. The size_hint body computes the lower bound with quotient and
remainder to replace usize::div_ceil. Its mathematical contract uses unbounded
natural numbers, so adding three in the specification introduces no machine
overflow premise. The adapted body must prove its own machine addition safe.
The independent partitionFrom_size_hint theorem bounds the number of pending
tokens between that lower bound and the remaining byte length.
