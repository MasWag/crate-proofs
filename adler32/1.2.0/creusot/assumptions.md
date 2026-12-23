# Reader model assumptions

The release calls a user-supplied implementation of `std::io::Read`. Its return value and the bytes it writes are external inputs to the checksum. The verification workspace adds a `ReaderModel` bound. A conforming implementation supplies a finite sequence of observations ending at the first empty read or error. The native blanket implementation preserves the ability to pass ordinary Rust readers at runtime. Formal callers must supply the observation and meet the entry precondition. In particular, the proof configuration has no `ReaderModel` implementation for `std::io::Empty`.

| Boundary | Caller supplies | Modeled behavior on a returning call |
| --- | --- | --- |
| Entry to `adler32` | A transcript satisfying `complete` | Each positive chunk has between 1 and 5552 bytes. The final event contains an empty success or the original error. |
| `Read::read` | A next event whose successful payload fits the actual destination | Success reports precisely the payload length and places those bytes at the start of the post-call destination. A positive success removes one event from the receiver's observation. An error returns the modeled error value. |
| Terminal read | The same per-call precondition | The model imposes no constraint on later receiver state. A reader may resume producing bytes after returning zero. |
| Other operations | The pinned Creusot standard models and Rust target | Arithmetic, bounds, slices, mutable borrows, logic sequences and error-value equality are interpreted by those models. Error payload inspection and downcasting have separate runtime observations in the differential tests. |

The observation depends on the receiver value. A reader that chooses bytes using outside state may lack such an observation. The concrete `OneByte` witness supplies its own observation from an `Option<u8>`. Its constructor, actual read body, and implementation of the trait contract are separate targets. A caller's external reader can block, panic, or run indefinitely. The model promises neither return from an individual read nor termination for an infinite positive transcript. Destructor effects, allocation failures and OS I/O are outside its scope.

The checksum helpers are application proof targets in the same Creusot workspace. The Aeneas theorems and native differential assertions supply no axioms to the reader proof.
