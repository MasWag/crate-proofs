# integer-encoding 4.1.0

The [Aeneas workspace](aeneas/README.md) contains the tracked release snapshot, maintained Lean models, specifications and proofs. Each verification backend has an independent Cargo workspace.

The [Creusot workspace](creusot/README.md) supplements Aeneas with proofs for all ten built-in `VarInt::decode_var` implementations. The [Aeneas inventory](aeneas/aeneas/profiles/default/coverage.json) covers the other 80 built-in scalar contracts. Together the profiles cover all 90 scalar method instances on the reviewed 64-bit target. The [decoder results](creusot/results.md) distinguish partial correctness for eight wrappers from checked termination of both 64-bit decoders. Generic and async I/O remain outside this coverage.
