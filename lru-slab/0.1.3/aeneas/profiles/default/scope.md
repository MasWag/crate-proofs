# Aeneas coverage

The observations use the represented slots, count, free-list head and LRU-list tail. Their representation premises do not establish invariant preservation by mutating operations. The private `alloc` helper has a checked free-list pop contract. The private `link_at_head` contract proves the exact list edits and updated endpoints when inserting a distinct in-bounds key ahead of the former head, including the empty list case. The `unlink` helper is extracted for inspection.

The wider original-source extraction of allocation, insertion, removal, and element access emitted external axioms for iterator `map`, `chain`, boxed-slice `FromIterator::from_iter`, `u32::saturating_mul`, and `Option::as_ref`. These operations are needed to model slab creation, growth or public mutations. The profile therefore does not establish slot initialization, growth, recency-list preservation, free-list preservation, or iterator correctness.
