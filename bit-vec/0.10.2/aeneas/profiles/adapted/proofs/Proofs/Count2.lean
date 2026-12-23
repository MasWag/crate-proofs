import Proofs.Count

/-! # `count_zeros` and `all` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

noncomputable def zerosB (x : B) : Usize := Classical.choose (L.count_zeros_ok x)
theorem count_zeros_eq (x : B) : inst.count_zeros x = ok (zerosB L x) := (Classical.choose_spec (L.count_zeros_ok x)).1
theorem zerosB_val (x : B) : (zerosB L x).val = L.w - popcount L.w (L.toNat x) := (Classical.choose_spec (L.count_zeros_ok x)).2

theorem popcount_le (n : Nat) : popcount L.w n ≤ L.w := by
  unfold popcount; exact le_trans (List.length_filter_le _ _) (by simp)

theorem popSum_le_mul (s : List B) (i : Nat) (hi : i ≤ s.length) : popSum L s i ≤ i * L.w := by
  induction i with
  | zero => simp [popSum]
  | succ i ih =>
    rw [popSum_succ L s i (by omega)]
    have := ih (by omega)
    have := popcount_le L (L.toNat s[i])
    rw [Nat.succ_mul]; omega

theorem count_false_eq (l : List Bool) : l.count false = l.length - l.count true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := List.count_le_length (a := true) (l := l)
    cases a <;> simp at * <;> omega

theorem blocksFor_mul_eq (n : Nat) : blocksFor L.w n * L.w = n + (L.w - n % L.w) % L.w := by
  have hw := w_pos L
  rcases Nat.eq_zero_or_pos (n % L.w) with h | h
  · rw [blocksFor_of_mod_zero L n h, h, Nat.sub_zero, Nat.mod_self]; simp
  · rw [blocksFor_of_mod_pos L n h, Nat.mod_eq_of_lt (by omega : L.w - n % L.w < L.w)]
    have := Nat.div_add_mod n L.w
    have := Nat.mod_lt n hw
    rw [Nat.succ_mul, Nat.mul_comm]; omega

theorem count_zeros_loop_spec (v : BitVec B) (hmax : v.storage.val.length * L.w ≤ U64.max) :
    adapted.BitVec.count_zeros_adapted_loop inst v 0#u64 0#usize ⦃ r =>
      r.val = v.storage.val.length * L.w - popSum L v.storage.val v.storage.val.length ⦄ := by
  unfold adapted.BitVec.count_zeros_adapted_loop
  apply loop.spec_decr_nat (fun (x : U64 × Usize) => v.storage.val.length - x.2.val)
    (fun x => x.2.val ≤ v.storage.val.length ∧ x.1.val = x.2.val * L.w - popSum L v.storage.val x.2.val)
  · intro x hx
    obtain ⟨sum, i⟩ := x
    simp only at hx
    obtain ⟨hi, hsum⟩ := hx
    unfold adapted.BitVec.count_zeros_adapted_loop.body
    by_cases hlt : i < alloc.vec.Vec.len v.storage
    · simp only [hlt, ite_true]
      have hlt' : i.val < v.storage.val.length := by scalar_tac
      have hlt'' : i.val < v.storage.length := hlt'
      step as ⟨t, ht⟩
      simp only [count_zeros_eq L, bind_ok]
      have hpc : (zerosB L t).val ≤ 64 := by rw [zerosB_val]; have := w_le L; omega
      have hcast : (UScalar.cast UScalarTy.U64 (zerosB L t)).val = (zerosB L t).val := by scalar_tac
      simp only [lift, bind_ok]
      have hle1 := popSum_le_mul L v.storage.val i.val (by omega)
      have hle2 := popSum_le_mul L v.storage.val (i.val + 1) (by omega)
      rw [popSum_succ L _ _ hlt'] at hle2
      have hpcle := popcount_le L (L.toNat v.storage.val[i.val])
      have hmul : (i.val + 1) * L.w ≤ v.storage.val.length * L.w := Nat.mul_le_mul_right _ (by omega)
      step as ⟨sum1, hsum1⟩
      · rw [hcast, hsum, zerosB_val, ht]; rw [Nat.succ_mul] at hle2 hmul; omega
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hsum1, hcast, hsum, zerosB_val, hi', popSum_succ L _ _ hlt', ht]
      rw [Nat.succ_mul] at hle2 ⊢; omega
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = v.storage.val.length := by scalar_tac
      simp only [] ; rw [hsum, this]
  · exact ⟨by simp, by simp [popSum]⟩

theorem count_zeros_eq_model (v : BitVec B) (hv : Valid L v) (hsize : v.nbits.val + L.w ≤ 2 ^ 64) :
    ∃ c : U64, adapted.BitVec.count_zeros_adapted inst v = ok c ∧ c.val = (model L v).count false := by
  have hv' := (valid_iff L v).1 hv
  have hw := w_pos L
  have hstor : v.storage.val.length * L.w = v.nbits.val + (L.w - v.nbits.val % L.w) % L.w := by
    rw [hv'.1]; exact blocksFor_mul_eq L _
  have hext : (L.w - v.nbits.val % L.w) % L.w < L.w := Nat.mod_lt _ hw
  have hmax : v.storage.val.length * L.w ≤ U64.max := by
    have h64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    rw [hstor, h64]; omega
  obtain ⟨c, hc, hcv⟩ := spec_iff_exists.1 (count_zeros_loop_spec L v hmax)
  have hpop := popSum_le L v hv _ (le_refl _)
  have hcnt := model_count_true L v hv
  have hlen : (model L v).length = v.nbits.val := by simp [model]
  unfold adapted.BitVec.count_zeros_adapted BitVec.ensure_invariant
  simp only [bind_ok, bits_eq L, BitVec.len]
  have hbw : (bitsU L).val = L.w := bitsU_val L
  have hbnz : (bitsU L).val ≠ 0 := by omega
  rw [count_false_eq, hlen, hcnt]
  apply spec_iff_exists.1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨ex, hex⟩
  simp only [hc, bind_ok, lift]
  have hcast : (UScalar.cast UScalarTy.U64 ex).val = ex.val := by
    have : ex.val < 64 := by rw [hex, hi3, hi2, hbw]; have := w_le L; omega
    scalar_tac
  step as ⟨r, hr⟩
  · rw [hcast, hcv, hex, hi3, hi2, hbw, hstor]; omega
  rw [hr, hcast, hcv, hex, hi3, hi2, hbw, hstor]; omega

end
end bit_vec.Proofs

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem testBit_low_ones (m t : Nat) : (2 ^ m - 1).testBit t = decide (t < m) := by
  rw [Nat.testBit_two_pow_sub_one]

theorem mask_for_bits_spec (n : Usize) :
    mask_for_bits inst n ⦃ m => L.toNat m = 2 ^ (L.w - (L.w - n.val % L.w) % L.w) - 1 ⦄ := by
  have hw := w_pos L
  unfold mask_for_bits
  simp only [zero_eq L, not_eq L, bits_eq L, bind_ok]
  have hbw : (bitsU L).val = L.w := bitsU_val L
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hs : i3.val = (L.w - n.val % L.w) % L.w := by rw [hi3, hi2, hi1, hbw]
  have hslt : i3.val < L.w := by rw [hs]; exact Nat.mod_lt _ hw
  apply spec_mono (shr_spec L _ i3 hslt)
  intro m hm
  rw [hm, toNat_notB, toNat_zeroB, Nat.sub_zero, ← hs]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftRight, testBit_low_ones, testBit_low_ones]
  simp only [decide_eq_decide]; omega

theorem blocksFor_pred_lt (n : Nat) (h : 0 < blocksFor L.w n) : (blocksFor L.w n - 1) * L.w < n := by
  have hw := w_pos L
  have := blocksFor_mul_eq L n
  have : (L.w - n % L.w) % L.w < L.w := Nat.mod_lt _ hw
  have : L.w ≤ blocksFor L.w n * L.w := Nat.le_mul_of_pos_left _ h
  rw [Nat.sub_mul, Nat.one_mul]; omega

theorem all_true_iff (v : BitVec B) (hv : Valid L v) :
    (model L v).all id = true ↔ ∀ j (hj : j < v.storage.val.length),
      L.toNat (v.storage.val[j]) = 2 ^ (min L.w (v.nbits.val - j * L.w)) - 1 := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    apply Nat.eq_of_testBit_eq
    intro t
    rw [block_testBit L v hv j hj, testBit_low_ones]
    by_cases ht : t < L.w
    · by_cases hk : j * L.w + t < v.nbits.val
      · have := h ((model L v)[j * L.w + t]'(by simpa using hk)) (List.getElem_mem _)
        rw [model_getElem] at this
        simp only [id] at this
        simp [ht, hk, this]; omega
      · simp [ht, hk]; omega
    · simp [ht]
  · intro h b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rw [model_getElem]
    have hk' : k < v.nbits.val := by simpa using hk
    have hj : k / L.w < v.storage.val.length := by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk'
    have ht : k % L.w < L.w := Nat.mod_lt _ hw
    have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
    have := congrArg (fun x => x.testBit (k % L.w)) (h _ hj)
    rw [block_testBit L v hv _ hj, testBit_low_ones, hkk] at this
    simp only [id]
    have hlt : k % L.w < min L.w (v.nbits.val - k / L.w * L.w) := by omega
    simp [ht, hk', hlt] at this
    exact this

theorem all_loop_spec (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.all_adapted_loop inst (zeroB L) v (notB L (zeroB L)) 0#usize ⦃ r =>
      r = (model L v).all id ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have hfull : ∀ j, j + 1 < v.storage.val.length → min L.w (v.nbits.val - j * L.w) = L.w := by
    intro j hj
    have h0 : 0 < blocksFor L.w v.nbits.val := by rw [← hv'.1]; omega
    have := blocksFor_pred_lt L _ h0
    rw [← hv'.1] at this
    have : (j + 1) * L.w ≤ (v.storage.val.length - 1) * L.w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  unfold adapted.BitVec.all_adapted_loop
  apply loop.spec_decr_nat (fun (x : B × Usize) => v.storage.val.length - x.2.val)
    (fun x => x.2.val ≤ v.storage.val.length ∧
      (x.2.val = 0 → x.1 = notB L (zeroB L)) ∧
      (0 < x.2.val → v.storage.val[x.2.val - 1]? = some x.1) ∧
      ∀ j (hj : j + 1 < x.2.val) (hj' : j < v.storage.val.length), L.toNat (v.storage.val[j]) = 2 ^ L.w - 1)
  · intro x hx
    obtain ⟨lw, i⟩ := x
    simp only at hx
    obtain ⟨hi, h0, hprev, hall⟩ := hx
    unfold adapted.BitVec.all_adapted_loop.body
    by_cases hlt : i < alloc.vec.Vec.len v.storage
    · simp only [hlt, ite_true]
      have hlt' : i.val < v.storage.val.length := by scalar_tac
      have hlt'' : i.val < v.storage.length := hlt'
      step as ⟨elem, helem⟩
      simp only [not_eq L, ne_eq L, bind_ok, toNat_notB, toNat_zeroB, Nat.sub_zero]
      split
      · rename_i hb
        apply (spec_ok _).mpr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
        have hipos : 0 < i.val := by
          rcases Nat.eq_zero_or_pos i.val with h | h
          · exfalso; apply hb; rw [h0 h, toNat_notB, toNat_zeroB]; simp
          · exact h
        show false = (model L v).all id
        symm; rw [Bool.eq_false_iff]; intro hT
        have := (all_true_iff L v hv).1 hT (i.val - 1) (by omega)
        rw [hfull (i.val - 1) (by omega)] at this
        have hp := hprev hipos
        rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at hp
        rw [hp] at this
        exact hb this
      · rename_i hb
        simp at hb
        step as ⟨i', hi'⟩
        refine ⟨by omega, fun h => absurd h (by omega), ?_, ?_, by omega⟩
        · intro _; simp only [hi', Nat.add_sub_cancel]; rw [List.getElem?_eq_getElem hlt', helem]
        · intro j hj hj'
          by_cases hji : j + 1 < i.val
          · exact hall j hji hj'
          · have hipos : 0 < i.val := by omega
            have := hprev hipos
            rw [show i.val - 1 = j by omega, List.getElem?_eq_getElem hj', Option.some_inj] at this
            rw [this]; exact hb
    · simp only [hlt, ite_false]
      have hge : i.val = v.storage.val.length := by scalar_tac
      apply spec_bind (mask_for_bits_spec L v.nbits)
      intro m hm
      simp only [eq_eq L, bind_ok]
      apply (spec_ok _).mpr
      show decide _ = _
      rcases Nat.eq_zero_or_pos v.storage.val.length with hl | hl
      · have hn : v.nbits.val = 0 := by
          have := hv'.1; rw [hl] at this; unfold blocksFor at this
          rcases Nat.eq_zero_or_pos v.nbits.val with h | h
          · exact h
          · exfalso; have : 1 ≤ (v.nbits.val + L.w - 1) / L.w := (Nat.le_div_iff_mul_le hw).2 (by omega); omega
        rw [h0 (by omega), hm, toNat_notB, toNat_zeroB, hn]
        have : (model L v).all id = true := by
          rw [List.all_eq_true]; intro b hb; simp [model, hn] at hb
        rw [this]; simp
      · have hstor := blocksFor_mul_eq L v.nbits.val
        rw [← hv'.1] at hstor
        have hs : (L.w - v.nbits.val % L.w) % L.w < L.w := Nat.mod_lt _ hw
        have hlast : min L.w (v.nbits.val - (v.storage.val.length - 1) * L.w) =
            L.w - (L.w - v.nbits.val % L.w) % L.w := by
          have hP : (v.storage.val.length - 1) * L.w + L.w = v.storage.val.length * L.w := by
            rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hl)
          omega
        have hp := hprev (by omega)
        rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at hp
        rw [← hp, hm]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, all_true_iff L v hv]
        simp only [hge]
        constructor
        · intro heq j hj
          by_cases hj' : j + 1 < v.storage.val.length
          · rw [hfull j hj']; exact hall j (by omega) hj
          · have : j = v.storage.val.length - 1 := by omega
            subst this; rw [hlast]; exact heq
        · intro h
          have := h (v.storage.val.length - 1) (by omega)
          rw [hlast] at this; exact this
  · exact ⟨by simp, fun _ => rfl, fun h => by simp at h, fun j hj _ => by simp at hj⟩

theorem all_eq_model (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.all_adapted inst v = ok ((model L v).all id) := by
  unfold adapted.BitVec.all_adapted BitVec.ensure_invariant
  simp only [bind_ok, zero_eq L, not_eq L]
  exact eq_ok_of_spec (all_loop_spec L v hv)

end
end bit_vec.Proofs
