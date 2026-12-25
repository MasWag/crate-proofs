import Contracts
/- Arithmetic and set lemmas from the adapted profile MutBase and SetOps,
   checked directly against the new release extraction. -/
open Aeneas Aeneas.Std Aeneas.Std.WP Result bit_set WordModel
namespace SubsetProofs
variable {t : UScalarTy}
@[simp] theorem zero_val : (zero t).val = 0 := by cases t <;> rfl

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

theorem word_eq_iff (x y : (UScalar t)) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem word_val_lt (x : (UScalar t)) : x.val < 2 ^ t.numBits := by
  exact x.hBounds

theorem tb_hi (x : (UScalar t)) (j : Nat) (hj : t.numBits ≤ j) : x.val.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (word_val_lt x) (Nat.pow_le_pow_right (by norm_num) hj))

theorem tb_and (x y : (UScalar t)) (j : Nat) : (x &&& y).val.testBit j = (x.val.testBit j && y.val.testBit j) := by
  rw [UScalar.val_and, Nat.testBit_and]

theorem word_ext (x y : (UScalar t)) (h : ∀ j, j < t.numBits → x.val.testBit j = y.val.testBit j) : x = y := by
  rw [word_eq_iff]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < t.numBits
  · exact h j hj
  · rw [tb_hi x j (by omega), tb_hi y j (by omega)]

theorem word_eq_zero_iff (x : (UScalar t)) : x = zero t ↔ ∀ j, j < t.numBits → x.val.testBit j = false := by
  constructor
  · rintro rfl j _; simp
  · intro h; apply word_ext; intro j hj; rw [h j hj]; simp

theorem atBit_of_lt (st : List (UScalar t)) (i : Nat) (h : i / t.numBits < st.length) :
    atBit st i = (st[i / t.numBits]).val.testBit (i % t.numBits) := by
  simp only [atBit]; rw [List.getElem?_eq_getElem h]

theorem atBit_of_ge (st : List (UScalar t)) (i : Nat) (h : st.length ≤ i / t.numBits) : atBit st i = false := by
  simp only [atBit]; rw [List.getElem?_eq_none h]


theorem mem_members_inv (s : set.BitSet (UScalar t)) (hv : Valid s) (i : Nat) :
    i ∈ members s ↔ atBit s.bit_vec.storage.val i = true := by
  simp only [members, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [hv.tail _ (by omega)] at h
    contradiction

theorem pos {n} (h : Supported n) : n ≠ 0 := by unfold Supported at h; omega

theorem number_blocks (I : bit_vec.BitBlock (UScalar t)) (w : Usize) (hI : Laws I w) (k : Usize) :
    ∃ n : Usize, util.blocks_for_bits I k = ok n ∧ n.val = blocks k.val t.numBits := by
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (UScalar.rem_spec k (y := w) (pos hI.supported))
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec k (y := w) (pos hI.supported)
  unfold util.blocks_for_bits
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
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.add_spec (x:=q) (y:=1#usize) (by scalar_tac))
    simp only [h0, ite_false, hz]
    refine ⟨z, rfl, ?_⟩
    simp at hzv
    rw [blocks, ← hI.width]
    rcases hI.supported with h | h | h | h <;> simp only [h] at hrv hqv ⊢ <;> omega

theorem subset_iff_bits (hw : Supported t.numBits) (a b : set.BitSet (UScalar t)) (ha : Valid a) (hb : Valid b) :
    members a ⊆ members b ↔
      ((∀ j, (h1 : j < a.bit_vec.storage.val.length) → (h2 : j < b.bit_vec.storage.val.length) →
        a.bit_vec.storage.val[j] &&& b.bit_vec.storage.val[j] = a.bit_vec.storage.val[j]) ∧
       (∀ j, b.bit_vec.storage.val.length ≤ j → (h1 : j < a.bit_vec.storage.val.length) →
        a.bit_vec.storage.val[j] = zero t)) := by
  set sa := a.bit_vec.storage.val
  set sb := b.bit_vec.storage.val
  have hbits : members a ⊆ members b ↔ ∀ k, atBit sa k = true → atBit sb k = true := by
    constructor
    · intro hs k hk
      have := hs ((mem_members_inv a ha k).mpr hk)
      exact (mem_members_inv b hb k).mp this
    · intro hk k hka
      exact (mem_members_inv b hb k).mpr (hk k ((mem_members_inv a ha k).mp hka))
  rw [hbits]
  have e1 : ∀ j q, q < t.numBits → (t.numBits * j + q) / t.numBits = j := by
    rcases hw with h|h|h|h <;> rw [h] <;> intros <;> omega
  have e2 : ∀ j q, q < t.numBits → (t.numBits * j + q) % t.numBits = q := by
    rcases hw with h|h|h|h <;> rw [h] <;> intros <;> omega
  constructor
  · intro hk
    constructor
    · intro j h1 h2
      apply word_ext
      intro q hq
      rw [tb_and]
      have := hk (t.numBits * j + q)
      rw [atBit_of_lt _ _ (by rw [e1 j q hq]; exact h1), atBit_of_lt _ _ (by rw [e1 j q hq]; exact h2)] at this
      simp only [e1 j q hq, e2 j q hq] at this
      cases hx : sa[j].val.testBit q <;> simp_all
    · intro j hj h1
      rw [word_eq_zero_iff]
      intro q hq
      have := hk (t.numBits * j + q)
      rw [atBit_of_lt _ _ (by rw [e1 j q hq]; exact h1), atBit_of_ge _ _ (by rw [e1 j q hq]; exact hj)] at this
      simp only [e1 j q hq, e2 j q hq] at this
      cases hx : sa[j].val.testBit q <;> simp_all
  · rintro ⟨hz, hs⟩ k hka
    have hj : k / t.numBits < sa.length := by
      by_contra hc; rw [atBit_of_ge _ _ (by omega)] at hka; exact Bool.false_ne_true hka
    rw [atBit_of_lt _ _ hj] at hka
    by_cases hjb : k / t.numBits < sb.length
    · rw [atBit_of_lt _ _ hjb]
      have := congrArg (fun x : (UScalar t) => x.val.testBit (k % t.numBits)) (hz (k / t.numBits) hj hjb)
      simp only [tb_and, hka] at this
      simpa using this
    · rw [hs (k / t.numBits) (by omega) hj] at hka; simp at hka

end SubsetProofs
