# Registered Aeneas profile contracts

The [version specification](../../../specification.md) defines the independent Hamming, Levenshtein and optimal string alignment (OSA) models. Each contract below requires the translated Rust function to return successfully. The two distance kernels take slices of Rust `char` values in input order.

| Translated entry point | Premises | Required observation |
| --- | --- | --- |
| Adapted `generic_hamming` | Both conversions to iterators succeed. Each iterator has a finite trace through its first `None`. For every left and right element, Rust `PartialEq::ne` succeeds with the supplied Boolean relation. The number of mismatches in the paired prefix fits in `usize`. | Equal trace lengths give Rust `Ok(count)`, including zero for two empty traces. Unequal lengths give Rust `Err(DifferentLengthArgs)`. Both are successful outer returns. |
| `levenshtein_scalars` | The sum of the slice lengths fits in `usize`. | The natural value of the result equals the Levenshtein prefix recurrence on the two complete slices. |
| `osa_distance_scalars` | The sum of the slice lengths and the right slice length plus one both fit in `usize`. | The natural value of the result equals the OSA prefix recurrence, including its restricted adjacent-transposition candidate. |

## Correspondence with strsim 0.11.1

The [Hamming patch](../../../verification/adaptations/hamming.patch) keeps the public generic signature. The wrapper converts the left input and then the right input and passes the resulting iterators by value to a private generic helper. The helper contains the release statements from counter initialization through the end of the loop. Each pass calls left `next` and then right `next`, including the pass that discovers unequal lengths. Only two `Some` values trigger a call to `ne`; a true result increments the checked counter. This source comparison establishes which operations were retained. The registered theorem targets the translated wrapper and helper. A proof of equivalence between the release Rust body and the refactored Rust body would be a separate result.

The [Levenshtein](../../../../verification/adaptations/levenshtein.md) and [OSA](../../../../verification/adaptations/osa.md) correspondence notes identify the release iterator, string and buffer operations replaced in the scalar kernels. The contracts cover those kernel bodies under the pinned vector model. Public string traversal, actual allocation success and equivalence to the release functions are outside their scope.

The [registered OSA kernel](../../../verification/adaptations/osa.rs) additionally binds `next_i = i + 1` and `next_j = j + 1` once per successful loop iteration. It uses these values for the same row and column indices and as the next loop counters. Both additions fit because the corresponding loop guard requires the current index to be strictly below a representable slice length. The row initialization, cell costs, transposition guard and row rotation retain their original definitions.
