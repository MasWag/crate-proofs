import Proofs.Release

/-! The release functions are polymorphic in B. Instantiate B at an unsigned
word with one of the bit widths supported by bit-vec 0.10.1, including usize.
The operator laws below restrict only the operations used by these proofs. -/
open Aeneas Aeneas.Std Result WP bit_set
open BitSetProofs.Rel
namespace BitSetWords
set_option maxHeartbeats 1200000

variable {t : UScalarTy}

def zero (t : UScalarTy) : UScalar t := ⟨0⟩
def one (t : UScalarTy) : UScalar t := ⟨1⟩

def Supported (n : Nat) := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

structure Laws (I : bit_vec.BitBlock (UScalar t)) (w : Usize) : Prop where
  width : w.val = t.numBits
  supported : Supported w.val
  bits : I.bits = ok w
  zero_op : I.zero = ok (zero t)
  one_op : I.one = ok (one t)
  clone : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = ok x
  sub : ∀ x y, I.coreopsarithSubInst.sub x y = x - y
  shl : ∀ (x : UScalar t) (n : Usize), I.coreopsbitShlSelfUsizeSelfInst.shl x n = x <<< n
  and : ∀ x y, I.coreopsbitBitAndInst.bitand x y = ok (x &&& y)
  ne : ∀ x y, I.corecmpEqInst.partialEqInst.ne x y = ok (decide (x ≠ y))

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

@[simp] theorem zero_val : (zero t).val = 0 := by cases t <;> rfl
@[simp] theorem one_val : (one t).val = 1 := by
  change (BitVec.ofNat t.numBits 1).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (UScalarTy.numBits_nonzero t))

theorem flag (b : Usize) (hb : b.val < t.numBits) :
    ∃ z : UScalar t, (one t <<< b) = ok z ∧ z.val = 2 ^ b.val := by
  refine ⟨⟨(one t).bv.shiftLeft b.val⟩, ?_, ?_⟩
  · show UScalar.shiftLeft_UScalar (one t) b = _
    unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
    rw [ite_eq_left (by simpa using hb)]
  · simp only [UScalar.val]
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft]
    rw [show (one t).bv.toNat = 1 from one_val]
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hb)

theorem pos {n} (h : Supported n) : n ≠ 0 := by unfold Supported at h; omega

theorem get (I : bit_vec.BitBlock (UScalar t)) (w : Usize) (hI : Laws I w)
    (bv : bit_vec.BitVec (UScalar t))
    (hlen : bv.storage.val.length = blocks bv.nbits.val t.numBits) (i : Usize)
    (hi : i.val < bv.nbits.val) :
    bit_vec.BitVec.get I bv i = ok (some (atBit bv.storage.val i.val)) := by
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec i (y := w) (pos hI.supported)
  obtain ⟨b, hb, hbv⟩ := ex_of_spec (UScalar.rem_spec i (y := w) (pos hI.supported))
  have hbt : b.val < t.numBits := by
    rw [hbv, ← hI.width]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero (pos hI.supported))
  obtain ⟨f, hf, hfv⟩ := flag b hbt
  have hlt : q.val < bv.storage.val.length := by
    rw [hlen, hqv, blocks, ← hI.width]
    rcases hI.supported with h | h | h | h <;> rw [h] <;> omega
  have hge : ¬ (i ≥ bv.nbits) := by scalar_tac
  simp only [bit_vec.BitVec.get, bit_vec.BitVec.ensure_invariant, hI.bits, hq, hb, hge, bind_ok, ite_false]
  simp [core.slice.Slice.get, alloc.vec.Vec.deref,
    core.option.Option.map,
    bit_vec.BitVec.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BBool.call_once,
    hI.one_op, hI.shl, hf, hI.and, hI.zero_op, hI.ne, atBit, hqv, hI.width]
  have hq' : i.val / t.numBits < bv.storage.val.length := by rwa [hqv, hI.width] at hlt
  rw [List.getElem?_eq_getElem hq']
  simp only [hfv, hbv, hI.width]
  have := land_two_pow_ne_zero (bv.storage.val[i.val / t.numBits]).val (i.val % t.numBits)
  by_cases h : (bv.storage.val[i.val / t.numBits]).val.testBit (i.val % t.numBits) <;> simp_all

theorem contains (I : bit_vec.BitBlock (UScalar t)) (w : Usize) (hI : Laws I w)
    (s : set.BitSet (UScalar t)) (hs : Valid s) (v : Usize) :
    set.BitSet.contains I s v = ok (decide (v.val ∈ members s)) := by
  unfold set.BitSet.contains
  simp only [bit_vec.BitVec.len, bind_ok]
  by_cases hv : v < s.bit_vec.nbits
  · have hv' : v.val < s.bit_vec.nbits.val := by scalar_tac
    simp only [hv, ite_true]
    unfold bit_vec.BitVec.Insts.CoreOpsIndexIndexUsizeBool.index
    rw [get I w hI _ hs.len v hv']
    cases h : atBit s.bit_vec.storage.val v.val <;>
      simp [core.option.Option.expect, Result.ofOption, members, hv', h]
  · have hv' : ¬ v.val < s.bit_vec.nbits.val := by scalar_tac
    simp [hv, members, hv']

theorem clone {B : Type} (I : bit_vec.BitBlock B)
    (hc : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = ok x) (s : set.BitSet B) :
    set.BitSet.Insts.CoreCloneClone.clone I s = ok s := by
  obtain ⟨s', hs', heq⟩ := ex_of_spec (Slice.clone_spec
    (clone := I.coremarkerCopyInst.cloneInst.clone) (s := s.bit_vec.storage.slice)
    (fun x _ => hc x))
  simp [set.BitSet.Insts.CoreCloneClone.clone, bit_vec.BitVec.Insts.CoreCloneClone.clone,
    bit_vec.BitVec.ensure_invariant, alloc.vec.CloneVec.clone, hs', ← heq]

def empty (B : Type) : set.BitSet B :=
  { bit_vec := { storage := alloc.vec.Vec.new B, nbits := 0#usize } }

theorem default (B : Type) : set.BitSet.Insts.CoreDefaultDefault.default B = ok (empty B) := by
  simp [set.BitSet.Insts.CoreDefaultDefault.default, bit_vec.BitVec.Insts.CoreDefaultDefault.default, empty]

theorem new_general (B : Type) : set.BitSet.new_general B = ok (empty B) := by
  simp [set.BitSet.new_general, default]

theorem empty_valid (t : UScalarTy) :
    Valid (empty (UScalar t)) ∧ members (empty (UScalar t)) = ∅ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := UScalarTy.numBits_nonzero t
    simp [empty, blocks, Nat.div_eq_of_lt (by omega : t.numBits - 1 < t.numBits)]
  · intro i h
    simp [empty, atBit]
  · simp [members, empty]

theorem from_bit_vec_general {B : Type} (bv : bit_vec.BitVec B) :
    set.BitSet.from_bit_vec_general bv = ok { bit_vec := bv } := rfl

theorem into_bit_vec {B : Type} (s : set.BitSet B) :
    set.BitSet.into_bit_vec s = ok s.bit_vec := rfl

theorem get_ref {B : Type} (s : set.BitSet B) :
    set.BitSet.get_ref s = ok s.bit_vec := rfl

theorem get_mut {B : Type} (s : set.BitSet B) :
    ∃ back, set.BitSet.get_mut s = ok (s.bit_vec, back) ∧
      ∀ bv', back bv' = { bit_vec := bv' } := ⟨_, rfl, fun _ => rfl⟩

theorem number_blocks (I : bit_vec.BitBlock (UScalar t)) (w : Usize) (hI : Laws I w) (k : Usize) :
    ∃ n : Usize, bit_vec.blocks_for_bits I k = ok n ∧ n.val = blocks k.val t.numBits := by
  obtain ⟨r, hr, hrv⟩ := ex_of_spec (UScalar.rem_spec k (y := w) (pos hI.supported))
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec k (y := w) (pos hI.supported)
  unfold bit_vec.blocks_for_bits
  simp only [hI.bits, hr, hq, bind_ok]
  by_cases h0 : r = 0#usize
  · have : r.val = 0 := by simp [h0]
    simp only [h0, ite_true]
    refine ⟨q, rfl, ?_⟩
    rw [blocks, ← hI.width]
    rcases hI.supported with h | h | h | h <;> simp only [h] at hrv hqv ⊢ <;> omega
  · have : r.val ≠ 0 := fun e => h0 (by scalar_tac)
    have hq_lt : q.val < k.val := by
      rw [hqv]
      exact Nat.div_lt_self (by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hrv; omega)
        (by have := hI.supported; unfold Supported at this; omega)
    obtain ⟨z, hz, hzv⟩ := addU q 1#usize (by scalar_tac)
    simp only [h0, ite_false, hz]
    refine ⟨z, rfl, ?_⟩
    simp at hzv
    rw [blocks, ← hI.width]
    rcases hI.supported with h | h | h | h <;> simp only [h] at hrv hqv ⊢ <;> omega

theorem and_zero (m : UScalar t) : zero t &&& m = zero t := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, zero_val, Nat.zero_and]

theorem fix_zero (I : bit_vec.BitBlock (UScalar t)) (w : Usize) (hI : Laws I w) (bv : bit_vec.BitVec (UScalar t))
    (hz : ∀ x ∈ bv.storage.val, x = (zero t)) (hlen : bv.storage.val.length = blocks bv.nbits.val t.numBits) :
    bit_vec.BitVec.fix_last_block I bv = ok bv := by
  obtain ⟨e, he, hev⟩ := ex_of_spec (UScalar.rem_spec bv.nbits (y := w) (pos hI.supported))
  unfold bit_vec.BitVec.fix_last_block bit_vec.BitVec.last_block_mut_with_mask
  simp only [bit_vec.BitVec.len, hI.bits, he, bind_ok]
  by_cases hpos : e > 0#usize
  · have hev' : 0 < e.val := by scalar_tac
    obtain ⟨f, hf, hfv⟩ := flag (t := t) e (by rw [hev, ← hI.width]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (pos hI.supported)))
    obtain ⟨m, hm, hmv⟩ := subU f (one t) (by simp [hfv])
    have hn : 1 ≤ bv.storage.val.length := by
      rw [hlen, blocks, ← hI.width]
      rcases hI.supported with h | h | h | h <;> simp only [h] at hev ⊢ <;> omega
    obtain ⟨n1, hn1, hn1v⟩ := subU (alloc.vec.Vec.len bv.storage) 1#usize (by simp; omega)
    have hlt : n1.val < bv.storage.val.length := by simp at hn1v; omega
    have hix : bv.storage.index_usize n1 = ok bv.storage.val[n1.val] := by
      simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hlt]
    have himx : bv.storage.index_mut_usize n1 = ok (bv.storage.val[n1.val], bv.storage.set n1) := by
      simp [alloc.vec.Vec.index_mut_usize, hix]
    have h0 : bv.storage.val[n1.val] = (zero t) := hz _ (List.getElem_mem hlt)
    simp only [hpos, ite_true, hI.one_op, hI.shl, hf, hI.sub, hm, hn1,
      alloc.vec.Vec.index_mut_slice_index, himx, bind_ok, hI.and, h0]
    have hset : bv.storage.set n1 (zero t) = bv.storage := by
      apply alloc.vec.Vec.ext; simp only [alloc.vec.Vec.set_val_eq]; rw [← h0]; simp
    simp [hset, and_zero]
  · simp only [hpos, ite_false, bind_ok]
    simp

theorem with_capacity_general (I : bit_vec.BitBlock (UScalar t)) (w : Usize) (hI : Laws I w) (k : Usize) :
    ∃ s, set.BitSet.with_capacity_general I k = ok s ∧ Valid s ∧ members s = ∅ ∧
      s.bit_vec.nbits = k ∧ s.bit_vec.storage.val.length = blocks k.val t.numBits := by
  obtain ⟨n, hn, hnv⟩ := number_blocks I w hI k
  have hcl : I.coremarkerCopyInst.cloneInst.clone (zero t) = ok (zero t) := hI.clone _
  obtain ⟨v, hv, hvv, hvl⟩ := ex_of_spec (alloc.vec.from_elem_spec I.coremarkerCopyInst.cloneInst (zero t) n hcl)
  have hfix := fix_zero I w hI { storage := v, nbits := k } (by intro x hx; rw [hvv] at hx; exact (List.eq_of_mem_replicate hx))
    (by simp [hvv, hnv])
  refine ⟨{ bit_vec := { storage := v, nbits := k } }, ?_, ?_, ?_, rfl, ?_⟩
  · simp [set.BitSet.with_capacity_general, bit_vec.BitVec.from_elem_general, hn, hI.zero_op, hv, hfix,
      set.BitSet.from_bit_vec_general]
  · refine ⟨by simp [hvv, hnv], ?_⟩
    intro j _; simp only [atBit, hvv]
    cases h : (List.replicate n.val (zero t))[j / t.numBits]? with
    | none => rfl
    | some b => have := List.eq_of_mem_replicate (List.mem_of_getElem? h); simp [this]
  · ext j; simp only [members, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _; simp only [atBit, hvv]
    cases h : (List.replicate n.val (zero t))[j / t.numBits]? with
    | none => simp
    | some b => have := List.eq_of_mem_replicate (List.mem_of_getElem? h); simp [this]
  · simp [hvv, hnv]

/-- A model dictionary for non-vacuity only. No claims about unused methods
    such as hashing are required for the contracts. -/
def dictionary (t : UScalarTy) (w : Usize) : bit_vec.BitBlock (UScalar t) := {
  coremarkerCopyInst := BuiltinCopy (UScalar t)
  coreopsarithAddInst := { add := fun x y => x + y }
  coreopsarithSubInst := { sub := fun x y => x - y }
  coreopsbitShlSelfUsizeSelfInst := { shl := fun x n => x <<< n }
  coreopsbitShrSelfUsizeSelfInst := { shr := fun x n => x >>> n }
  coreopsbitNotInst := { not := fun x => ok (~~~x) }
  coreopsbitBitAndInst := { bitand := fun x y => ok (x &&& y) }
  coreopsbitBitOrInst := { bitor := fun x y => ok (x ||| y) }
  coreopsbitBitXorInst := { bitxor := fun x y => ok (x ^^^ y) }
  coreopsarithRemInst := { rem := fun x y => x % y }
  coreopsbitBitOrAssignInst := { bitor_assign := fun x y => ok (x ||| y) }
  corecmpEqInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) } }
  corecmpOrdInst := {
    eqInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) } }
    partialOrdInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) },
                        partial_cmp := fun x y => ok (some (compare x.val y.val)) }
    cmp := fun x y => ok (compare x.val y.val) }
  corehashHashInst := { hash := fun _ _ h => ok h }
  bits := ok w
  bytes := ok (UScalar.mk (ty := .Usize) (BitVec.ofNat _ (w.val / 8)))
  from_byte := fun b => ok (UScalar.cast t b)
  count_ones := fun x => ok ⟨BitVec.ofNat _ ((List.range t.numBits).filter (fun i => x.val.testBit i)).length⟩
  count_zeros := fun x => ok ⟨BitVec.ofNat _ ((List.range t.numBits).filter (fun i => (~~~x).val.testBit i)).length⟩
  zero := ok (zero t)
  one := ok (one t)
}

theorem laws (t : UScalarTy) (w : Usize) (hw : w.val = t.numBits) (hs : Supported w.val) :
    Laws (dictionary t w) w := by
  exact ⟨hw, hs, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- C2 and C19 on each built-in block type. The first conjunct supplies a
    non-vacuity witness. The second applies to any matching dictionary. -/
def Contracts (t : UScalarTy) (w : Usize) : Prop :=
  (∃ I : bit_vec.BitBlock (UScalar t), Laws I w) ∧
  ∀ I : bit_vec.BitBlock (UScalar t), Laws I w →
    (∀ k : Usize, ∃ s, set.BitSet.with_capacity_general I k = ok s ∧ Valid s ∧ members s = ∅ ∧
      s.bit_vec.nbits = k ∧ s.bit_vec.storage.val.length = blocks k.val t.numBits) ∧
    (∀ s : set.BitSet (UScalar t), Valid s → ∀ i : Usize,
      set.BitSet.contains I s i = ok (decide (i.val ∈ members s)))

theorem contracts (t : UScalarTy) (w : Usize) (hw : w.val = t.numBits) (hs : Supported w.val) :
    Contracts t w :=
  ⟨⟨_, laws t w hw hs⟩, fun I h => ⟨with_capacity_general I w h, contains I w h⟩⟩

theorem u8_contracts : Contracts .U8 8#usize :=
  contracts _ _ rfl (Or.inl rfl)

theorem u16_contracts : Contracts .U16 16#usize :=
  contracts _ _ rfl (Or.inr (Or.inl rfl))

theorem u32_contracts : Contracts .U32 32#usize :=
  contracts _ _ rfl (Or.inr (Or.inr (Or.inl rfl)))

theorem u64_contracts : Contracts .U64 64#usize :=
  contracts _ _ rfl (Or.inr (Or.inr (Or.inr rfl)))

theorem usize_contracts : ∃ w, Contracts .Usize w := by
  rcases System.Platform.numBits_eq with h | h
  · exact ⟨32#usize, contracts _ _ (by rw [UScalarTy.Usize_numBits_eq, h]; rfl)
      (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨64#usize, contracts _ _ (by rw [UScalarTy.Usize_numBits_eq, h]; rfl)
      (Or.inr (Or.inr (Or.inr rfl)))⟩

end BitSetWords
