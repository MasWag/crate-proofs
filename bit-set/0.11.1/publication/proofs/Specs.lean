import Model

/-!
# Formal statements of the bit-set contracts (profile `default`)

Unchanged release bodies (bit-set 0.11.1 and bit-vec 0.10.1). Statements are
the Lean form of specification.md C1–C3, C5–C7, C19, C24 and C31 (C24 `remove`
is stated and proved, but not claimed: its transitive axioms include the Aeneas
library `core.fmt.Formatter` type axiom), for
`B = u32` with a `LawfulU32` instance (premise T5) where the body needs one,
and assuming T1 (`Valid`) on input sets.
-/

open Aeneas Aeneas.Std Result
open BitSetModel

namespace BitSetSpecs
open bit_set

/-- The empty set with no storage. -/
def EmptyRepr (s : set.BitSet U32) : Prop :=
  Valid s ∧ elems s = ∅ ∧ nbits s = 0 ∧ s.bit_vec.storage.val = []

/-- C1 `BitSet::new()` (u32). -/
def new_spec : Prop := ∃ s, set.BitSetU32.new = ok s ∧ EmptyRepr s

/-- C1 `BitSet::<u32>::new_general()`. -/
def new_general_spec : Prop := ∃ s, set.BitSet.new_general U32 = ok s ∧ EmptyRepr s

/-- C1 `Default::default()` for `BitSet<u32>`. -/
def default_spec : Prop :=
  ∃ s, set.BitSet.Insts.CoreDefaultDefault.default U32 = ok s ∧ EmptyRepr s

/-- C2 `with_capacity_general(k)` (B = u32). -/
def with_capacity_general_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ k : Usize,
    ∃ s, set.BitSet.with_capacity_general I k = ok s ∧ Valid s ∧ elems s = ∅ ∧
      nbits s = k.val ∧ nblocks s = (k.val + 31) / 32

/-- C3 `from_bit_vec(bv)` (u32): the representation is taken unchanged. -/
def from_bit_vec_spec : Prop :=
  ∀ bv : bit_vec.BitVec U32, ∃ s, set.BitSetU32.from_bit_vec bv = ok s ∧ s.bit_vec = bv ∧
    (Inv bv → Valid s ∧ elems s = elemsBV bv ∧ nbits s = bv.nbits.val)

/-- C3 `from_bit_vec_general(bv)` (B = u32). -/
def from_bit_vec_general_spec : Prop :=
  ∀ bv : bit_vec.BitVec U32, ∃ s, set.BitSet.from_bit_vec_general bv = ok s ∧ s.bit_vec = bv ∧
    (Inv bv → Valid s ∧ elems s = elemsBV bv ∧ nbits s = bv.nbits.val)

/-- C5 `into_bit_vec`. -/
def into_bit_vec_spec : Prop :=
  ∀ s : set.BitSet U32, set.BitSet.into_bit_vec s = ok s.bit_vec

/-- C6 `get_ref`. -/
def get_ref_spec : Prop :=
  ∀ s : set.BitSet U32, set.BitSet.get_ref s = ok s.bit_vec

/-- C7 `get_mut`: forward value and backward function. -/
def get_mut_spec : Prop :=
  ∀ s : set.BitSet U32, ∃ back, set.BitSet.get_mut s = ok (s.bit_vec, back) ∧
    ∀ bv', back bv' = { bit_vec := bv' }

/-- C19 `contains` for every `usize`. -/
def contains_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ v : Usize, set.BitSet.contains I s v = ok (decide (v.val ∈ elems s))

/-- C24 `remove` for every `usize`. -/
def remove_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ v : Usize, ∃ r s', set.BitSet.remove I s v = ok (r, s') ∧
      r = decide (v.val ∈ elems s) ∧ Valid s' ∧ elems s' = (elems s).erase v.val ∧
      nbits s' = nbits s ∧ nblocks s' = nblocks s ∧ (v.val ∉ elems s → s' = s)

/-- C31 `Clone::clone`: exact representation. -/
def clone_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32),
    set.BitSet.Insts.CoreCloneClone.clone I s = ok s

end BitSetSpecs
