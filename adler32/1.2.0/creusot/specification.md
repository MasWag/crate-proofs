# Generic reader contract

The target is the default-feature release function `adler32<R: std::io::Read>(reader: R)`. Each call to `read` receives the same 5552-byte buffer. Let an event describe the outcome of a returning call. For `Ok(n)`, the event carries the first `n` bytes of the buffer **after that call**. The reader contract supplies the bound `n <= 5552`. Bytes beyond that prefix may contain earlier data. The first `Ok(0)` or `Err(e)` is terminal for this invocation, even when the reader could yield more events.

Let `xs` concatenate the positive-length event payloads, in order, preceding the first terminal event. Start with integers `(a,b) = (1,0)`. For each byte `x` in `xs`, set `a = (a + x) mod 65521`, then `b = (b + a) mod 65521`.

| First terminal event | Required observation |
| --- | --- |
| `Ok(0)` | Return `Ok(a + 65536*b)`. An immediately empty read returns `Ok(1)`. |
| `Err(e)` | Return `Err(e)`, propagating the error from that call, including a custom payload or `Interrupted`. |

The function makes exactly one read per event through the terminal event. This distinguishes a retry after `Interrupted` and an extra read after an empty success. Payload identity needs a model that distinguishes individual errors, or a separate checked argument for forwarding the original Rust value. Error-kind equality alone would establish a weaker observation.

## Boundary and termination

The read model relates the reader immediately before and after each call, its result, and the post-call buffer contents. An external reader can return short reads, perform side effects, block, panic, or violate its documented count bound in safe Rust. The contract addresses conforming calls that return normally, and does not specify external side effects. A trace describes observed calls and allows arbitrary chunk boundaries. Assuming a reader always has a fixed immutable byte stream would narrow this domain.

In the Creusot workspace, `ReaderModel` supplies a logical transcript for the receiver. The entry precondition `complete` selects a nonempty finite transcript of positive chunks of at most 5552 bytes followed by exactly one empty success or error. This transcript ends at the first terminal event even if the actual reader could return more data later. The external `Read::read` contract requires its next successful chunk to fit the particular destination slice. A positive read consumes exactly that event. A terminal call leaves the receiver's future unconstrained. The loop counts modeled calls in ghost state and requires that count to equal the entry transcript length at each return.

Formal instantiation requires a `ReaderModel` implementation whose `Read` behavior satisfies this external contract. A reader driven by mutable external state may have no suitable observation of its receiver. The native blanket marker implementation admits every `Read` at runtime. The formal results apply only within the modeled domain. Equality for `io::Error` preserves the modeled error value. Concrete payload accessors, downcasts, and external I/O effects are outside the specification.

A finite prefix of positive events followed by a terminal event specifies a finite result if all those calls and the local computations terminate. An unconditional termination claim would exclude readers that supply positive lengths indefinitely or block within a call. A formal claim of conditional termination requires checked progress of the loop and terminating callees under the finite-trace premise. Ordinary return postconditions alone establish partial correctness.

The release uses `RollingAdler32::new`, `update_buffer` on each successful nonempty prefix, and `hash`. The [version specification](../specification.md) defines their arithmetic contracts. Evidence must identify whether the reader proof checks their bodies, uses checked summaries in the same verifier, or relies on an explicit correspondence with the Aeneas proofs. Separate tools require a correspondence argument for the code and both specifications. An assumed checksum primitive alone cannot establish release algorithm correctness.
