import Proofs

/-! Statement check: each audited theorem has exactly the type of its `*_spec`. -/

example : BitSetSpecs.contains_spec := BitSetProofs.contains
example : BitSetSpecs.remove_spec := BitSetProofs.remove
example : BitSetSpecs.insert_present_spec := BitSetProofs.insert_present
example : BitSetSpecs.insert_absent_spec := BitSetProofs.insert_absent
example : BitSetSpecs.insert_max_spec := BitSetProofs.insert_max
example : BitSetSpecs.count_spec := BitSetProofs.count
example : BitSetSpecs.len_spec := BitSetProofs.len
example : BitSetSpecs.is_empty_spec := BitSetProofs.is_empty
example : BitSetSpecs.make_empty_spec := BitSetProofs.make_empty
example : BitSetSpecs.clear_spec := BitSetProofs.clear
example : BitSetSpecs.reset_spec := BitSetProofs.reset
example : BitSetSpecs.truncate_spec := BitSetProofs.truncate
example : BitSetSpecs.union_with_spec := BitSetProofs.union_with
example : BitSetSpecs.intersect_with_spec := BitSetProofs.intersect_with
example : BitSetSpecs.difference_with_spec := BitSetProofs.difference_with
example : BitSetSpecs.symmetric_difference_with_spec := BitSetProofs.symmetric_difference_with
example : BitSetSpecs.is_subset_spec := BitSetProofs.is_subset
example : BitSetSpecs.is_superset_spec := BitSetProofs.is_superset
example : BitSetSpecs.clone_from_spec := BitSetProofs.clone_from
example : BitSetSpecs.extend_spec := BitSetProofs.extend
example : BitSetSpecs.extend_max_spec := BitSetProofs.extend_max
example : BitSetSpecs.from_iter_spec := BitSetProofs.from_iter
example : BitSetSpecs.iter_spec := BitSetProofs.iter
example : BitSetSpecs.union_spec := BitSetProofs.union
example : BitSetSpecs.intersection_spec := BitSetProofs.intersection
example : BitSetSpecs.difference_spec := BitSetProofs.difference
example : BitSetSpecs.symmetric_difference_spec := BitSetProofs.symmetric_difference
example : BitSetSpecs.iter_next_spec := BitSetProofs.iter_next
example : BitSetSpecs.two_next_spec := BitSetProofs.two_next
example : BitSetSpecs.intersection_next_spec := BitSetProofs.intersection_next
example : BitSetSpecs.iter_count_spec := BitSetProofs.iter_count
example : BitSetSpecs.two_count_spec := BitSetProofs.two_count
example : BitSetSpecs.intersection_count_spec := BitSetProofs.intersection_count
example : BitSetSpecs.iter_size_hint_spec := BitSetProofs.iter_size_hint
example : BitSetSpecs.two_size_hint_spec := BitSetProofs.two_size_hint
example : BitSetSpecs.intersection_size_hint_spec := BitSetProofs.intersection_size_hint
example : BitSetSpecs.iter_size_reachable_spec := BitSetProofs.iter_size_reachable
example : BitSetSpecs.two_size_reachable_spec := BitSetProofs.two_size_reachable
example : BitSetSpecs.iter_clone_spec := BitSetProofs.iter_clone
example : BitSetSpecs.two_clone_spec := BitSetProofs.two_clone
example : BitSetSpecs.intersection_clone_spec := BitSetProofs.intersection_clone
example : BitSetSpecs.eq_spec := BitSetProofs.eq
example : BitSetSpecs.cmp_spec := BitSetProofs.cmp
example : BitSetSpecs.partial_cmp_spec := BitSetProofs.partial_cmp
example : BitSetSpecs.is_disjoint_spec := BitSetProofs.is_disjoint
example : BitSetSpecs.cmp_laws_spec := BitSetProofs.cmp_laws
example : BitSetSpecs.shrink_to_fit_spec := BitSetProofs.shrink_to_fit
example : BitSetSpecs.from_bytes_general_spec := BitSetProofs.from_bytes_general
example : BitSetSpecs.from_bytes_general_overflow_spec := BitSetProofs.from_bytes_general_overflow

/-- Anchor so the managed audit builds this module (the `example`s above are the check). -/
theorem BitSetCheck.statements_checked : True := trivial
