# Verification assumptions

The generic `Flags` bodies are conditional on the contracts of dynamically
dispatched methods and the narrowed `LawfulBits` interface. Bit observation
and retention agree on the set of represented positions. Emptiness is the
empty set, containment is subset, intersection tests for a shared bit, and
difference and union have their pointwise set meanings. Equality of lawful bit
values is equality of their represented sets. Termination is part of
the interface. A Rust implementation can override a default with different
behavior. The checked generic clients apply where the used operations meet
these contracts.

The concrete profile instantiates the interface with primitive `u32`
operations and a one-word `U32Flags<D>` representation. The declaration
provider supplies an arbitrary ordered static slice. Concrete bodies and trait
refinements tie the abstraction to positions 0 through 31, and checked
extensionality relates equality of the position sets to equality of the
`u32` words. The positional proof uses Creusot's `#[bitwise_proof]` encoding
and the installed Why3 BV32 predicate `(==)`, which describes equality of
all 32 positions. It uses the Why3 standard library's BV32 extensionality
axiom. The Rust application defines no additional bitvector axioms.

The unmodified Creusot standard model provides slice length, indexed access
and the scalar view of `str`. The local `str::is_empty` contract states
that the scalar view is empty. The local monomorphic `<str as PartialEq>::eq`
contract states equality of entire scalar views. Both classify ordinary
standard-library operations as terminating. UTF-8's unique encoding relates
these scalar observations to bytewise comparisons. These contracts model the
standard library boundary.

The parser additionally models the standard-library Unicode trim, literal
lowercase hexadecimal-prefix test and removal, splitting on the literal
vertical bar, and `u32::from_str_radix` at radix 16. Its trimming model uses
the pinned core library's White_Space set. The split model yields every segment
in order, including empty segments, and distinguishes a pending empty segment
from a finished split. The radix model accepts an optional single leading
plus and then a nonempty sequence of ASCII hexadecimal digits whose value
fits `u32`. It models successful numeric values and failure. The standard
library wrappers specialize these operations to the exact arguments in the
release parser. The shared parser loop, token dispatch and all error-kind
classification have checked obligations.
See the [text boundary evidence](text-boundaries.md) and [parser source](src/parser.rs).

The proofs observe scalar strings, sets of bits, iterator state, and the first
parse error in the no-std error-kind representation. Formatting,
allocation behavior, pointer identity, and error messages carrying owned text
fall outside these observations.
