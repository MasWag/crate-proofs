import Model
open Aeneas Aeneas.Std Result bit_set BitSetModel
namespace SubsetSpecs
def is_subset_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    set.BitSet.is_subset I a b = ok (decide (elems a ⊆ elems b))

def is_superset_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    set.BitSet.is_superset I a b = ok (decide (elems b ⊆ elems a))
end SubsetSpecs

/- The unsigned-word semantics follow the managed Words supplement.
   These laws restrict just the operators on the release subset path. -/
namespace WordModel

variable {t : UScalarTy}

def zero (t : UScalarTy) : UScalar t := ⟨0⟩
def Supported (n : Nat) := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

structure Laws (I : bit_vec.BitBlock (UScalar t)) (w : Usize) : Prop where
  width : w.val = t.numBits
  supported : Supported w.val
  bits : I.bits = ok w
  zero_op : I.zero = ok (zero t)
  clone : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = ok x
  and : ∀ x y, I.coreopsbitBitAndInst.bitand x y = ok (x &&& y)
  eq : ∀ x y, I.corecmpEqInst.partialEqInst.eq x y = ok (decide (x = y))

def atBit (st : List (UScalar t)) (i : Nat) : Bool :=
  match st[i / t.numBits]? with
  | some b => b.val.testBit (i % t.numBits)
  | none => false

def blocks (n w : Nat) := (n + (w-1)) / w

structure Valid (s : set.BitSet (UScalar t)) : Prop where
  len : s.bit_vec.storage.val.length = blocks s.bit_vec.nbits.val t.numBits
  tail : ∀ i, s.bit_vec.nbits.val ≤ i → atBit s.bit_vec.storage.val i = false

def members (s : set.BitSet (UScalar t)) : Finset Nat :=
  (Finset.range s.bit_vec.nbits.val).filter (fun i => atBit s.bit_vec.storage.val i = true)

def Contract (t : UScalarTy) (w : Usize) : Prop :=
  (∃ I : bit_vec.BitBlock (UScalar t), Laws I w) ∧
  ∀ I : bit_vec.BitBlock (UScalar t), Laws I w →
    ∀ a b, Valid a → Valid b →
      set.BitSet.is_subset I a b = ok (decide (members a ⊆ members b)) ∧
      set.BitSet.is_superset I a b = ok (decide (members b ⊆ members a))

end WordModel
