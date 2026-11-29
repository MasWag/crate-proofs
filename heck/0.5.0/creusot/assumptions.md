# Standard-library assumptions and observation scope

The executable conversion algorithm, classification dispatcher, case-expansion
collection loops, positional cuts, output assembly, and concrete owned wrappers
must have checked bodies. No contract assumes that a heck conversion is correct.
The following boundary contracts concern Rust standard-library operations that
Creusot 0.14.0 does not model adequately for this application.

| Boundary | Assumed observation | Checked callers and limits |
| --- | --- | --- |
| `char::is_alphanumeric`, `is_lowercase`, `is_uppercase` | Terminating calls return the corresponding opaque pinned Rust Unicode predicate. | The classification dispatcher is checked. The Unicode tables themselves are not proved. No additional lowercase/uppercase disjointness axiom is introduced. |
| `str::chars` | Its initial remaining sequence is the input string's complete scalar sequence, in order; construction terminates. | The preparation loop and its sequence invariant are checked. No UTF-8 byte-offset or borrowed-slice contract is claimed. |
| `char::to_lowercase`, `to_uppercase` | Constructors terminate and initialize the iterator to the corresponding ordered scalar expansion. Lower expansions have length 1–2 and upper expansions length 1–3 for the pinned Unicode tables. | Explicit collection loops are checked, including progress. These are scalar mappings; Rust's contextual whole-string lowercase operation is not substituted. |
| Three raw standard iterator `next` operations | A terminating call returns and removes exactly the first remaining scalar, or returns `None` with the exact exhausted state unchanged. | Local `Iterator` bodies, trait refinements, production laws and consumers are checked. The thin raw-operation wrappers are trusted standard-library boundaries. |
| Finite `Vec<char>` iterator collection into `String` | Termination under the allocation model. | `collect_string` uses termination-only trust. Its output-content postcondition is checked against the stock `FromIterator`/iterator models; the application mapping is not trusted. |

The stock Creusot sequence, vector, string and iterator models are also part of
the trust base. In particular, vector growth and string allocation do not model
physical allocation failure or resource exhaustion. The termination statements
are under these models and the explicitly terminating primitives above. They do
not establish identical resource usage, performance or allocation behavior to
the release, nor a general Rust standard-library implementation proof.

The pinned verification compiler uses Unicode 17.0.0. A native full-scalar census
checks expansion lengths and classification consistency for that binary; it is
separate evidence, not a proof of the Unicode tables. A comparison using another
Rust release must state its Unicode version separately.

The modeled result is the complete scalar sequence of the owned `String`.
Pointer identity, allocation layout, formatter options, callbacks, partial
writes and `fmt::Error` behavior are outside these contracts. The original
formatting path is not replaced by an assumed successful output contract.
