import Common
open Aeneas Aeneas.Std Result bit_set
namespace CountProofs
variable {t : UScalarTy}

-- Generalization of the range argument in adapted/Proofs/Mutation.lean.
theorem card_filter_range (p : Nat → Bool) (m : Nat) :
    ((Finset.range m).filter (fun i => p i = true)).card = (List.range m).countP p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append]
    by_cases hp : p m = true
    · rw [ite_eq_left hp, Finset.card_insert_of_notMem (by simp), ih]; simp [hp]
    · rw [ite_eq_right hp, ih]; simp [hp]

theorem bits_sum (st : List (UScalar t)) :
    (List.range (t.numBits * st.length)).countP (atBit st) = (st.map pop).sum := by
  have hn := Nat.pos_of_ne_zero (UScalarTy.numBits_nonzero t)
  induction st with
  | nil => simp
  | cons b st ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.range_add, List.countP_append, List.countP_map]
    have e1 : (List.range t.numBits).countP (atBit (b :: st)) = pop b := by
      unfold pop
      rw [← List.countP_eq_length_filter]
      apply List.countP_congr
      intro i hi
      have : i < t.numBits := List.mem_range.mp hi
      simp [atBit, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
    have e2 : (List.range (t.numBits * st.length)).countP
        (atBit (b :: st) ∘ (fun x => t.numBits + x)) =
        (List.range (t.numBits * st.length)).countP (atBit st) := by
      apply List.countP_congr
      intro i _
      have h : (t.numBits + i) / t.numBits = i / t.numBits + 1 := by
        simpa only [Nat.mul_one, Nat.add_comm 1] using Nat.mul_add_div hn 1 i
      simp [atBit, h, Nat.add_mod_left]
    rw [e1, e2, ih]
    simp

theorem card (s : set.BitSet (UScalar t)) (hv : Valid s) :
    (members s).card = (s.bit_vec.storage.val.map pop).sum := by
  have e : members s = (Finset.range (t.numBits * s.bit_vec.storage.val.length)).filter
      (fun i => atBit s.bit_vec.storage.val i = true) := by
    ext i
    simp only [members, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hb⟩
      refine ⟨?_, hb⟩
      by_contra! hc
      rw [Nat.mul_comm] at hc
      have hd := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (UScalarTy.numBits_nonzero t))).mpr hc
      simp [atBit, List.getElem?_eq_none hd] at hb
    · rintro ⟨_, hb⟩
      refine ⟨?_, hb⟩
      by_contra! hc
      rw [hv.tail i hc] at hb
      contradiction
  rw [e, card_filter_range, bits_sum]

theorem bound (s : set.BitSet (UScalar t)) : (members s).card ≤ Usize.max := by
  unfold members
  apply le_trans (Finset.card_filter_le _ _)
  rw [Finset.card_range]
  scalar_tac

theorem pop_zero (b : UScalar t) : pop b = 0 ↔ b = zero t := by
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    rw [zero_val]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < t.numBits
    · have hn : (List.range t.numBits).filter (fun i => b.val.testBit i) = [] :=
        List.length_eq_zero_iff.mp h
      by_contra! ne
      have hm : i ∈ (List.range t.numBits).filter (fun i => b.val.testBit i) := by
        simp [hi, ne]
      simp [hn] at hm
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b.bv.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · rintro rfl
    simp [pop]

theorem all_zero (xs : List (UScalar t)) :
    xs.all (fun x => decide (x = zero t)) = true ↔ (xs.map pop).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true, ih, decide_eq_true_eq, List.map_cons, List.sum_cons,
      Nat.add_eq_zero_iff, pop_zero]

end CountProofs
