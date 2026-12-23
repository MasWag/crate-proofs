import Proofs.Count2

/-! # `util::reverse_bits` and `to_bytes` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

theorem reverse_bits_loop_spec (byte : U8) :
    adapted.reverse_bits_adapted_loop byte 0#u8 0#i32 ⦃ r =>
      ∀ t, r.val.testBit t = (decide (t < 8) && byte.val.testBit (7 - t)) ⦄ := by
  unfold adapted.reverse_bits_adapted_loop
  apply loop.spec_decr_nat (fun (x : U8 × I32) => 8 - x.2.toNat)
    (fun x => 0 ≤ x.2.val ∧ x.2.val ≤ 8 ∧
      ∀ t, x.1.val.testBit t = (decide (t < 8) && decide (7 < t + x.2.toNat) && byte.val.testBit (7 - t)))
  · intro x hx
    obtain ⟨res, i⟩ := x
    simp only at hx
    obtain ⟨hi0, hi8, hinv⟩ := hx
    unfold adapted.reverse_bits_adapted_loop.body
    by_cases hlt : i < 8#i32
    · simp only [hlt, ite_true]
      have hlt' : i.val < 8 := by scalar_tac
      have hnat : i.toNat < 8 := by scalar_tac
      have hival : (i.toNat : Int) = i.val := by scalar_tac
      step as ⟨i1, hi1, _⟩
      have hi1v : i1.val = 2 ^ i.toNat := by
        rw [hi1]; simp only [Nat.one_shiftLeft]
        apply Nat.mod_eq_of_lt
        have : 2 ^ i.toNat < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hnat
        simpa [U8.size, U8.numBits] using this
      simp only [lift, bind_ok]
      have hand : (byte &&& i1).val = byte.val &&& 2 ^ i.toNat := by rw [UScalar.val_and, hi1v]
      by_cases hb : (byte &&& i1) != 0#u8
      · simp only [hb, ite_true]
        have hbit : byte.val.testBit i.toNat = true := by
          rw [← two_pow_ne_zero_and_iff, ← hand]
          intro h0; apply (bne_iff_ne.mp hb); exact UScalar.eq_of_val_eq (by simpa using h0)
        step as ⟨i3, hi3⟩
        have hi3n : (i3.val).toNat = 7 - i.toNat := by scalar_tac
        step as ⟨i4, hi4, _⟩
        have hi4v : i4.val = 2 ^ (7 - i.toNat) := by
          rw [hi4, hi3n]; simp only [Nat.one_shiftLeft]
          apply Nat.mod_eq_of_lt
          have : 2 ^ (7 - i.toNat) < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
          simpa [U8.size, U8.numBits] using this
        step as ⟨i5, hi5⟩
        have hi5n : i5.toNat = i.toNat + 1 := by scalar_tac
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro t
        rw [UScalar.val_or, Nat.testBit_or, hinv, hi4v, Nat.testBit_two_pow, hi5n]
        by_cases ht : t = 7 - i.toNat
        · subst ht
          have : 7 - (7 - i.toNat) = i.toNat := by omega
          simp [this, hbit]; omega
        · have : ¬ (7 - i.toNat = t) := fun h => ht h.symm
          simp only [this, decide_false, Bool.or_false]
          by_cases h8 : t < 8
          · have : (7 < t + i.toNat) ↔ (7 < t + (i.toNat + 1)) := by omega
            simp [h8, this]
          · simp [h8]
      · have h0 : byte.val &&& i1.val = 0 := by simpa using hb
        have hb' : (byte &&& i1 != 0#u8) = false := by simpa only [Bool.not_eq_true] using hb
        simp only [hb', Bool.false_eq_true, ite_false]
        have hbit : byte.val.testBit i.toNat = false := by
          rw [hi1v] at h0
          by_contra hc
          exact (two_pow_ne_zero_and_iff _ _).2 (by simpa using hc) h0
        step as ⟨i5, hi5⟩
        have hi5n : i5.toNat = i.toNat + 1 := by scalar_tac
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro t
        rw [hinv, hi5n]
        by_cases h8 : t < 8
        · by_cases ht : t = 7 - i.toNat
          · subst ht
            have : 7 - (7 - i.toNat) = i.toNat := by omega
            simp [this, hbit]
          · have : (7 < t + i.toNat) ↔ (7 < t + (i.toNat + 1)) := by omega
            simp [h8, this]
        · simp [h8]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have h8 : i.toNat = 8 := by scalar_tac
      intro t
      rw [hinv, h8]
      by_cases h : t < 8 <;> simp [h] <;> omega
  · refine ⟨by simp, by simp, ?_⟩
    intro t; simp; intro h1 h2; omega

theorem reverse_bits_eq (byte : U8) :
    ∃ r : U8, adapted.reverse_bits_adapted byte = ok r ∧
      ∀ t, r.val.testBit t = (decide (t < 8) && byte.val.testBit (7 - t)) :=
  spec_iff_exists.1 (reverse_bits_loop_spec byte)

end bit_vec.Proofs

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

/-- Padded bit `j`: the model bit when `j < nbits`, else `false`. -/
def padBit (v : BitVec B) (j : Nat) : Bool := decide (j < v.nbits.val) && bitAt L v.storage.val j

theorem to_bytes_inner_spec (v : BitVec B) (hv : Valid L v) (bi : Usize) (hbi : bi.val * 8 + 7 ≤ Usize.max) :
    adapted.BitVec.to_bytes_adapted_loop0_loop0 inst v.storage v.nbits bi 0#u8 0#usize ⦃ b =>
      ∀ t, b.val.testBit t = (decide (t < 8) && padBit L v (bi.val * 8 + t)) ⦄ := by
  unfold adapted.BitVec.to_bytes_adapted_loop0_loop0
  apply loop.spec_decr_nat (fun (x : U8 × Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ ∀ t, x.1.val.testBit t = (decide (t < x.2.val) && padBit L v (bi.val * 8 + t)))
  · intro x hx
    obtain ⟨byte, k⟩ := x
    simp only at hx
    obtain ⟨hk, hinv⟩ := hx
    unfold adapted.BitVec.to_bytes_adapted_loop0_loop0.body
    by_cases hlt : k < 8#usize
    · simp only [hlt, ite_true]
      have hk8 : k.val < 8 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨off, hoff⟩
      have hold : ∀ t, t ≠ k.val → (decide (t < k.val) && padBit L v (bi.val * 8 + t)) =
          (decide (t < k.val + 1) && padBit L v (bi.val * 8 + t)) := by
        intro t ht
        by_cases h : t < k.val
        · simp [h, show t < k.val + 1 by omega]
        · simp [h, show ¬ t < k.val + 1 by omega]
      by_cases hoffn : off < v.nbits
      · simp only [hoffn, ite_true]
        have hoffv : off.val < v.nbits.val := by scalar_tac
        have hidx := index_eq L v off hv
        rw [hidx, model_getElem? L v off.val, if_pos hoffv]
        simp only [bind_ok]
        have hpad : padBit L v (bi.val * 8 + k.val) = bitAt L v.storage.val off.val := by
          unfold padBit; rw [show bi.val * 8 + k.val = off.val by rw [hoff, hi1]]; simp [hoffv]
        split
        · rename_i hbit
          step as ⟨i2, hi2, _⟩
          try simp only [bind_ok]
          step as ⟨k', hk'⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [hk']
          intro t
          rw [UScalar.val_or, Nat.testBit_or, hinv]
          have hi2v : i2.val = 2 ^ k.val := by
            rw [hi2, Nat.one_shiftLeft]; apply Nat.mod_eq_of_lt
            have : 2 ^ k.val < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hk8
            simpa [U8.size, U8.numBits] using this
          rw [hi2v, Nat.testBit_two_pow]
          by_cases ht : t = k.val
          · subst ht; simp [hpad, hbit]
          · rw [← hold t ht]; simp [Ne.symm ht]
        · rename_i hbit
          try simp only [bind_ok]
          step as ⟨k', hk'⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [hk']
          intro t
          rw [hinv]
          by_cases ht : t = k.val
          · subst ht; simp [hpad, hbit]
          · exact hold t ht
      · simp only [hoffn, ite_false]
        have hoffv : ¬ off.val < v.nbits.val := by scalar_tac
        try simp only [bind_ok]
        step as ⟨k', hk'⟩
        refine ⟨by omega, ?_, by omega⟩
        simp only [hk']
        intro t
        rw [hinv]
        by_cases ht : t = k.val
        · subst ht
          have : padBit L v (bi.val * 8 + k.val) = false := by
            unfold padBit; rw [show bi.val * 8 + k.val = off.val by rw [hoff, hi1]]; simp [hoffv]
          simp [this]
        · exact hold t ht
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : k.val = 8 := by scalar_tac
      intro t; rw [hinv, this]
  · exact ⟨by simp, fun t => by simp⟩

theorem byteBits_rev (r b : U8) (hr : ∀ t, r.val.testBit t = (decide (t < 8) && b.val.testBit (7 - t))) :
    byteBits r.val = (List.range 8).map (fun k => b.val.testBit k) := by
  unfold byteBits
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  rw [hr, show 7 - (7 - k) = k by omega]; simp; omega

theorem to_bytes_outer_spec (v : BitVec B) (hv : Valid L v) (len : Usize)
    (hlen : len.val * 8 ≤ Usize.max + 1) :
    adapted.BitVec.to_bytes_adapted_loop0 inst v.storage v.nbits len (alloc.vec.Vec.with_capacity U8 len) 0#usize ⦃ bs =>
      bs.val.length = len.val ∧
      bs.val.flatMap (fun b => byteBits b.val) = (List.range (len.val * 8)).map (padBit L v) ⦄ := by
  unfold adapted.BitVec.to_bytes_adapted_loop0
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec U8 × Usize) => len.val - x.2.val)
    (fun x => x.2.val ≤ len.val ∧ x.1.val.length = x.2.val ∧
      x.1.val.flatMap (fun b => byteBits b.val) = (List.range (x.2.val * 8)).map (padBit L v))
  · intro x hx
    obtain ⟨res, bi⟩ := x
    simp only at hx
    obtain ⟨hbi, hres, hinv⟩ := hx
    unfold adapted.BitVec.to_bytes_adapted_loop0.body
    by_cases hlt : bi < len
    · simp only [hlt, ite_true]
      have hlt' : bi.val < len.val := by scalar_tac
      have hb8 : bi.val * 8 + 7 ≤ Usize.max := by
        have : (bi.val + 1) * 8 ≤ len.val * 8 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      apply spec_bind (to_bytes_inner_spec L v hv bi hb8)
      intro byte hbyte
      obtain ⟨r, hr, hrv⟩ := reverse_bits_eq byte
      rw [hr]; simp only [bind_ok]
      step as ⟨res1, hres1⟩
      step as ⟨bi1, hbi1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hres1]; simp [hres, hbi1]
      · rw [hres1, List.flatMap_append, hinv, hbi1, show (bi.val + 1) * 8 = bi.val * 8 + 8 by ring,
          List.range_add, List.map_append, List.map_map]
        congr 1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [byteBits_rev r byte hrv]
        apply List.map_congr_left
        intro k hk
        simp only [List.mem_range] at hk
        simp [hbyte, hk, Function.comp]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : bi.val = len.val := by scalar_tac
      exact ⟨by rw [hres, this], by rw [hinv, this]⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩

theorem to_bytes_eq (v : BitVec B) (hv : Valid L v) (hsize : v.nbits.val + 7 ≤ Usize.max) :
    ∃ bs, adapted.BitVec.to_bytes_adapted inst v = ok bs ∧
      bs.val.length = (v.nbits.val + 7) / 8 ∧
      bs.val.flatMap (fun b => byteBits b.val) =
        model L v ++ List.replicate ((8 - v.nbits.val % 8) % 8) false := by
  unfold adapted.BitVec.to_bytes_adapted BitVec.ensure_invariant
  simp only [bind_ok]
  apply spec_iff_exists.1
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  have hlenv : ∀ (i2 : Usize), i2.val = (if v.nbits.val % 8 = 0 then 0 else 1) →
      (do let len ← q + i2
          adapted.BitVec.to_bytes_adapted_loop0 inst v.storage v.nbits len
            (alloc.vec.Vec.with_capacity U8 len) 0#usize) ⦃ bs =>
        bs.val.length = (v.nbits.val + 7) / 8 ∧
        bs.val.flatMap (fun b => byteBits b.val) =
          model L v ++ List.replicate ((8 - v.nbits.val % 8) % 8) false ⦄ := by
    intro i2 hi2
    have hl : q.val + i2.val = (v.nbits.val + 7) / 8 := by
      rw [hq, hi2]; split <;> omega
    step as ⟨len, hlen⟩
    have h8 : len.val * 8 = v.nbits.val + (8 - v.nbits.val % 8) % 8 := by
      rw [hlen, hl]; omega
    apply spec_mono (to_bytes_outer_spec L v hv len (by omega))
    intro bs ⟨h1, h2⟩
    refine ⟨by rw [h1, hlen, hl], ?_⟩
    rw [h2, h8, List.range_add, List.map_append]
    congr 1
    · unfold model; apply List.map_congr_left; intro j hj; simp at hj; simp [padBit, hj]
    · rw [List.map_map]
      apply List.eq_replicate_iff.2
      refine ⟨by simp, ?_⟩
      intro b hb
      simp only [List.mem_map, List.mem_range, Function.comp] at hb
      obtain ⟨j, _, rfl⟩ := hb
      simp [padBit]
  split
  · rename_i h
    simp only [bind_ok]
    exact hlenv 0#usize (by have : r.val = 0 := by scalar_tac
                            simp [show v.nbits.val % 8 = 0 by rw [← hr]; exact this])
  · rename_i h
    simp only [bind_ok]
    exact hlenv 1#usize (by have : r.val ≠ 0 := by intro h'; apply h; scalar_tac
                            simp [show v.nbits.val % 8 ≠ 0 by rw [← hr]; exact this])

end
end bit_vec.Proofs
