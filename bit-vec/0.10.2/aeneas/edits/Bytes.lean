import Table
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs
open bit_vec.Spec
def byteBits (b : Nat) : List Bool :=
  (List.range 8).map (fun k => b.testBit (7 - k))
section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

/-- Padded bit `j`: the model bit when `j < nbits`, else `false`. -/
def padBit (v : BitVec B) (j : Nat) : Bool := decide (j < v.nbits.val) && bitAt L v.storage.val j

theorem to_bytes_inner_spec (v : BitVec B) (hv : Valid L v) (bi : Usize) (hbi : bi.val * 8 + 7 ≤ Usize.max) :
    BitVec.to_bytes_loop0_loop0 inst ⟨0#usize,8#usize⟩ v.storage v.nbits bi 0#u8 ⦃ b =>
      ∀ t, b.val.testBit t = (decide (t < 8) && padBit L v (bi.val * 8 + t)) ⦄ := by
  unfold BitVec.to_bytes_loop0_loop0
  apply loop.spec_decr_nat (fun (x : core.ops.range.Range Usize × U8) => 8 - x.1.start.val)
    (fun x => x.1.end = 8#usize ∧ x.1.start.val ≤ 8 ∧
      ∀ t, x.2.val.testBit t = (decide (t < x.1.start.val) && padBit L v (bi.val * 8 + t)))
  · rintro ⟨r,byte⟩ ⟨he,hk,hinv⟩
    simp only at he hk hinv
    unfold BitVec.to_bytes_loop0_loop0.body
    by_cases hlt : r.start.val < r.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec r hlt)
      rintro ⟨o,r'⟩ ⟨ho,hk',he'⟩
      simp only [ho]
      have hk8 : r.start.val < 8 := by rw [he] at hlt; exact hlt
      step as ⟨i1, hi1⟩
      step as ⟨off, hoff⟩
      have hold : ∀ t, t ≠ r.start.val → (decide (t < r.start.val) && padBit L v (bi.val * 8 + t)) =
          (decide (t < r.start.val + 1) && padBit L v (bi.val * 8 + t)) := by
        intro t ht
        by_cases h : t < r.start.val
        · simp [h, show t < r.start.val + 1 by omega]
        · simp [h, show ¬ t < r.start.val + 1 by omega]
      by_cases hoffn : off < v.nbits
      · simp only [hoffn, ite_true]
        have hoffv : off.val < v.nbits.val := by scalar_tac
        have hidx := index_eq L v off hv
        rw [hidx, model_getElem? L v off.val, ite_eq_left hoffv]
        simp only [bind_ok]
        have hpad : padBit L v (bi.val * 8 + r.start.val) = bitAt L v.storage.val off.val := by
          unfold padBit; rw [show bi.val * 8 + r.start.val = off.val by rw [hoff, hi1]]; simp [hoffv]
        split
        · rename_i hbit
          step as ⟨i2, hi2, _⟩
          simp only [lift, bind_ok]
          apply (spec_ok _).mpr
          refine ⟨he'.trans he, by simp only; omega, ?_, by simp only; omega⟩
          simp only [hk']
          intro t
          rw [UScalar.val_or, Nat.testBit_or, hinv]
          have hi2v : i2.val = 2 ^ r.start.val := by
            rw [hi2, Nat.one_shiftLeft]; apply Nat.mod_eq_of_lt
            have : 2 ^ r.start.val < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hk8
            simpa [U8.size, U8.numBits] using this
          rw [hi2v, Nat.testBit_two_pow]
          by_cases ht : t = r.start.val
          · subst ht; simp [hpad, hbit]
          · rw [← hold t ht]; simp [Ne.symm ht]
        · rename_i hbit
          apply (spec_ok _).mpr
          refine ⟨he'.trans he, by simp only; omega, ?_, by simp only; omega⟩
          simp only [hk']
          intro t
          rw [hinv]
          by_cases ht : t = r.start.val
          · subst ht; simp [hpad, hbit]
          · exact hold t ht
      · simp only [hoffn, ite_false]
        have hoffv : ¬ off.val < v.nbits.val := by scalar_tac
        apply (spec_ok _).mpr
        refine ⟨he'.trans he, by simp only; omega, ?_, by simp only; omega⟩
        simp only [hk']
        intro t
        rw [hinv]
        by_cases ht : t = r.start.val
        · subst ht
          have : padBit L v (bi.val * 8 + r.start.val) = false := by
            unfold padBit; rw [show bi.val * 8 + r.start.val = off.val by rw [hoff, hi1]]; simp [hoffv]
          simp [this]
        · exact hold t ht
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
      rintro ⟨o,r'⟩ ⟨ho,_⟩
      simp only [ho]
      apply (spec_ok _).mpr
      have : r.start.val = 8 := by rw [he] at hlt; scalar_tac
      intro t; rw [hinv, this]
  · exact ⟨rfl,by simp, fun t => by simp⟩

theorem byteBits_rev (r b : U8) (hr : ∀ t, r.val.testBit t = (decide (t < 8) && b.val.testBit (7 - t))) :
    byteBits r.val = (List.range 8).map (fun k => b.val.testBit k) := by
  unfold byteBits
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  rw [hr, show 7 - (7 - k) = k by omega]; simp; omega

theorem to_bytes_outer_spec (v : BitVec B) (hv : Valid L v) (len : Usize)
    (hlen : len.val * 8 ≤ Usize.max + 1) :
    BitVec.to_bytes_loop0 inst ⟨0#usize,len⟩ v.storage v.nbits (alloc.vec.Vec.with_capacity U8 len) ⦃ bs =>
      bs.val.length = len.val ∧
      bs.val.flatMap (fun b => byteBits b.val) = (List.range (len.val * 8)).map (padBit L v) ⦄ := by
  unfold BitVec.to_bytes_loop0
  apply loop.spec_decr_nat (fun (x : core.ops.range.Range Usize × alloc.vec.Vec U8) => len.val - x.1.start.val)
    (fun x => x.1.end = len ∧ x.1.start.val ≤ len.val ∧ x.2.val.length = x.1.start.val ∧
      x.2.val.flatMap (fun b => byteBits b.val) = (List.range (x.1.start.val * 8)).map (padBit L v))
  · rintro ⟨r0,res⟩ ⟨he,hbi,hres,hinv⟩
    simp only at he hbi hres hinv
    unfold BitVec.to_bytes_loop0.body
    by_cases hlt : r0.start.val < r0.end.val
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec r0 hlt)
      rintro ⟨o,r'⟩ ⟨ho,hbi1,he'⟩
      simp only [ho]
      have hlt' : r0.start.val < len.val := by rw [he] at hlt; exact hlt
      have hb8 : r0.start.val * 8 + 7 ≤ Usize.max := by
        have : (r0.start.val + 1) * 8 ≤ len.val * 8 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      apply spec_bind (to_bytes_inner_spec L v hv r0.start hb8)
      intro byte hbyte
      obtain ⟨r, hr, hrv⟩ := reverse_bits_eq byte
      rw [hr]; simp only [bind_ok]
      step as ⟨res1, hres1⟩
      refine ⟨he'.trans he, by omega, ?_, ?_, by omega⟩
      · rw [hres1]; simp [hres, hbi1]
      · rw [hres1, List.flatMap_append, hinv, hbi1, show (r0.start.val + 1) * 8 = r0.start.val * 8 + 8 by ring,
          List.range_add, List.map_append, List.map_map]
        congr 1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [byteBits_rev r byte hrv]
        apply List.map_congr_left
        intro k hk
        simp only [List.mem_range] at hk
        simp [hbyte, hk, Function.comp]
    · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec r0 (by omega))
      rintro ⟨o,r'⟩ ⟨ho,_⟩
      simp only [ho]
      apply (spec_ok _).mpr
      have : r0.start.val = len.val := by rw [he] at hlt; omega
      exact ⟨by rw [hres, this], by rw [hinv, this]⟩
  · exact ⟨rfl, by simp, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩

theorem to_bytes_eq (v : BitVec B) (hv : Valid L v) :
    ∃ bs, BitVec.to_bytes inst v = ok bs ∧
      bs.val.length = (v.nbits.val + 7) / 8 ∧
      bs.val.flatMap (fun b => byteBits b.val) =
        model L v ++ List.replicate ((8 - v.nbits.val % 8) % 8) false := by
  unfold BitVec.to_bytes BitVec.ensure_invariant
  simp only [bind_ok]
  apply spec_iff_exists.1
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  have hlenv : ∀ (i2 : Usize), i2.val = (if v.nbits.val % 8 = 0 then 0 else 1) →
      (do let len ← q + i2
          BitVec.to_bytes_loop0 inst ⟨0#usize,len⟩ v.storage v.nbits
            (alloc.vec.Vec.with_capacity U8 len)) ⦃ bs =>
        bs.val.length = (v.nbits.val + 7) / 8 ∧
        bs.val.flatMap (fun b => byteBits b.val) =
          model L v ++ List.replicate ((8 - v.nbits.val % 8) % 8) false ⦄ := by
    intro i2 hi2
    have hl : q.val + i2.val = (v.nbits.val + 7) / 8 := by
      rw [hq, hi2]; split <;> omega
    step as ⟨len, hlen⟩
    have h8 : len.val * 8 = v.nbits.val + (8 - v.nbits.val % 8) % 8 := by
      rw [hlen, hl]; omega
    have hsize : len.val * 8 ≤ Usize.max + 1 := by
      rw [hlen, hl]
      rcases Usize.bounds_eq with h | h <;> simp [Usize.max,U32.max,U64.max] at * <;> scalar_tac
    apply spec_mono (to_bytes_outer_spec L v hv len hsize)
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
