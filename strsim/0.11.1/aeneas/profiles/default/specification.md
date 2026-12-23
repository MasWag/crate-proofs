# Managed profile specification

The version's [independent specification and API ledger](../../../specification.md)
define the intended contracts and distinguish release-source observations
from proofs over adapted code.

The generic Hamming theorem assumes successful iterator construction, finite
traces for both iterators through the first exhaustion, a successful
`PartialEq::ne` corresponding to the supplied Boolean comparison for every
pair of elements, and a paired-prefix mismatch count that fits in `usize`.
It relates the Rust return value to the mathematical mismatch count when the
trace lengths agree and to `DifferentLengthArgs` otherwise.
