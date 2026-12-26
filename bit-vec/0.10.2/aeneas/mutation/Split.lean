import Proofs.Push

/-! # `split_off` on the release body -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs.Partition
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem bitAt_drop (s : List B) (m k : Nat) : bitAt L (s.drop m) k = bitAt L s (m * L.w + k) := by
  have hw := w_pos L
  have h2 : (m * L.w + k) / L.w = m + k / L.w := by rw [Nat.mul_comm, Nat.mul_add_div hw]
  have h3 : (m * L.w + k) % L.w = k % L.w := by rw [Nat.mul_comm, Nat.mul_add_mod]
  unfold bitAt blockVal
  rw [h2, h3, List.getElem?_drop, Nat.add_comm m]

theorem bitAt_append_single (a : List B) (x : B) (k : Nat) (hk : k / L.w = a.length) :
    bitAt L (a ++ [x]) k = (L.toNat x).testBit (k % L.w) := by
  unfold bitAt blockVal; rw [List.getElem?_append_right (by omega), hk, Nat.sub_self]; simp

theorem block_bit (s : List B) (j : Nat) (hj : j < s.length) (t : Nat) (ht : t < L.w) :
    (L.toNat s[j]).testBit t = bitAt L s (j * L.w + t) := by
  rw [bitAt_div_mod L _ _ _ ht, blockVal_of_lt L _ _ hj]

theorem testBit_ge_w (x : B) (t : Nat) (ht : L.w ≤ t) : (L.toNat x).testBit t = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (toNat_lt L x) (Nat.pow_le_pow_right (by decide) ht))

theorem bitAt_take (s : List B) (m k : Nat) :
    bitAt L (s.take m) k = (decide (k / L.w < m) && bitAt L s k) := by
  unfold bitAt blockVal
  rw [List.getElem?_take]
  by_cases h : k / L.w < m <;> simp [h]


def rest (it : core.slice.iter.Iter B) := it.slice.val.drop it.i

theorem next_eq (it : core.slice.iter.Iter B) :
    ∃ it', core.slice.iter.IteratorSliceIter.next it = ok ((rest it).head?, it') ∧
      rest it' = (rest it).tail := by
  unfold core.slice.iter.IteratorSliceIter.next rest
  split
  · rename_i h
    refine ⟨⟨it.slice,it.i+1⟩, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem (show it.i < it.slice.val.length from h)]
      rfl
    · simp [List.tail_drop]
  · rename_i h
    have he : it.slice.val.length ≤ it.i := by
      simp only [Slice.len, not_lt] at h; scalar_tac
    exact ⟨it, by simp [List.drop_eq_nil_of_le he], by simp [List.drop_eq_nil_of_le he]⟩

theorem split_loop1_spec (bits : Usize) (hbits : bits.val = L.w) (S acc : alloc.vec.Vec B) (b : Usize)
    (hb0 : 0 < b.val) (hbw : b.val < L.w) (w : Nat) (hacc : acc.val = [])
    (hwl : w < S.val.length) (it : core.slice.iter.Iter B)
    (hit : rest it = S.val.drop (w+1)) :
    BitVec.split_off_loop inst bits it acc b (S.val[w]'hwl) ⦃ r =>
      r.1.val.length = S.val.length - w - 1 ∧ r.2 = S.val[S.val.length - 1]'(by omega) ∧
      ∀ k, k / L.w < r.1.val.length → bitAt L r.1.val k = bitAt L S.val (w * L.w + b.val + k) ⦄ := by
  have hw := w_pos L

  unfold BitVec.split_off_loop
  apply loop.spec_decr_nat (fun (x : core.slice.iter.Iter B × alloc.vec.Vec B × B) => (rest x.1).length)
    (fun x => ∃ j : Nat, rest x.1 = S.val.drop j ∧ w + 1 ≤ j ∧ j ≤ S.val.length ∧
      x.2.1.val.length = j - w - 1 ∧ S.val[j-1]? = some x.2.2 ∧
      ∀ k, k / L.w < x.2.1.val.length → bitAt L x.2.1.val k = bitAt L S.val (w * L.w + b.val + k))
  · rintro ⟨it0,a,last⟩ ⟨j,he,hj0,hjl,hal,hlast,hab⟩
    simp only at hal hlast hab
    obtain ⟨it1,hnext,htail⟩ := next_eq it0
    rw [he, List.head?_drop] at hnext
    rw [he, List.tail_drop] at htail
    unfold BitVec.split_off_loop.body
    simp only [hnext,bind_ok]
    by_cases hlt' : j < S.val.length
    · rw [List.getElem?_eq_getElem hlt']
      let cur := S.val[j]
      obtain ⟨t, ht, htv⟩ := L.shr_ok last b hbw
      rw [ht]; simp only [bind_ok]
      step as ⟨i2, hi2⟩
      have hi2w : i2.val < L.w := by omega
      obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok cur i2 hi2w
      rw [ht1]; simp only [bind_ok, or_eq L]
      have hpush : a.val.length < Usize.max := by have := S.property; omega
      step as ⟨a2, ha2⟩

      have hlastv : last = S.val[j - 1]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hlast; exact (Option.some_inj.1 hlast).symm
      refine ⟨⟨j+1, htail, by omega, by omega, by rw [ha2]; simp [hal]; omega, ?_, ?_⟩, ?_⟩
      · rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hlt']
      · intro k hk
        rw [ha2] at hk ⊢
        have hkm : k % L.w < L.w := Nat.mod_lt _ hw
        have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
        by_cases hk1 : k / L.w < a.val.length
        · rw [bitAt_append_of_lt L _ _ _ hk1]; exact hab k hk1
        · have hkj : k / L.w = a.val.length := by simp at hk; omega
          rw [bitAt_append_single L _ _ _ hkj]
          rw [toNat_orB, Nat.testBit_or, htv, Nat.testBit_shiftRight, ht1v, Nat.testBit_mod_two_pow,
            Nat.testBit_shiftLeft, hi2, hbits, hlastv]
          have hkw : k / L.w * L.w = a.val.length * L.w := by rw [hkj]
          have hjw : (j - w - 1) * L.w + w * L.w = (j - 1) * L.w := by
            rw [← Nat.add_mul]; congr 1; omega
          have hjw2 : (j - 1) * L.w + L.w = j * L.w := by
            rw [← Nat.succ_mul, show (j - 1).succ = j by omega]
          have hal' : a.val.length * L.w = (j - w - 1) * L.w := by rw [hal]
          have hpos : w * L.w + b.val + k = (j - 1) * L.w + (b.val + k % L.w) := by omega
          rw [hpos]
          by_cases hlow : b.val + k % L.w < L.w
          · rw [← block_bit L S.val (j - 1) (by omega) (b.val + k % L.w) hlow]
            have : ¬ (L.w - b.val ≤ k % L.w) := by omega
            simp [hkm, this]
          · rw [testBit_ge_w L (S.val[j - 1]'(by omega)) (b.val + k % L.w) (by omega), Bool.false_or]
            have e : (j - 1) * L.w + (b.val + k % L.w) = j * L.w + (k % L.w - (L.w - b.val)) := by omega
            rw [e, ← block_bit L S.val j hlt' (k % L.w - (L.w - b.val)) (by omega)]
            simp [cur, hkm, show L.w - b.val ≤ k % L.w by omega]

      · simp only [htail, he, List.length_drop]; omega
    · rw [List.getElem?_eq_none (by omega)]
      apply (spec_ok _).mpr
      have hjS : j = S.val.length := by omega
      refine ⟨by rw [hal, hjS], ?_, hab⟩
      rw [hjS, List.getElem?_eq_getElem (l := S.val) (i := S.val.length - 1) (by omega)] at hlast
      exact (Option.some_inj.1 hlast).symm
  · exact ⟨w+1, hit, le_rfl, by omega, by simp [hacc], by simp, fun k hk => by simp [hacc] at hk⟩

end
end bit_vec.Proofs.Partition
