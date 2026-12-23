import Proofs

/-! Statement check: each audited theorem has exactly the type of its `*_spec`. -/

example : BitSetSpecs.new_spec := BitSetProofs.new
example : BitSetSpecs.new_general_spec := BitSetProofs.new_general
example : BitSetSpecs.default_spec := BitSetProofs.default
example : BitSetSpecs.with_capacity_general_spec := BitSetProofs.with_capacity_general
example : BitSetSpecs.from_bit_vec_spec := BitSetProofs.from_bit_vec
example : BitSetSpecs.from_bit_vec_general_spec := BitSetProofs.from_bit_vec_general
example : BitSetSpecs.into_bit_vec_spec := BitSetProofs.into_bit_vec
example : BitSetSpecs.get_ref_spec := BitSetProofs.get_ref
example : BitSetSpecs.get_mut_spec := BitSetProofs.get_mut
example : BitSetSpecs.contains_spec := BitSetProofs.contains
example : BitSetSpecs.clone_spec := BitSetProofs.clone

/-- Anchor so the managed audit builds this module (the `example`s above are the check). -/
theorem BitSetCheck.statements_checked : True := trivial
