import Proofs.Basic

open Aeneas.Std Result

namespace adler32

private theorem removal_modulo (b n x : Nat) (hn : n ≤ 4294967296) :
    (b + ((65521 + (4294967296 - n)) % 4294967296 * x) % 4294967296) %
      4294967296 =
    (b + (4294967296 + 65521 - n) * x) % 4294967296 := by
  have heq : 65521 + (4294967296 - n) = 4294967296 + 65521 - n := by omega
  rw [heq, Nat.mod_mul_mod, Nat.add_mod_mod]

private theorem remove_cast_val (n : Usize) :
    (UScalar.cast .U32 n).val = n.val % 4294967296 := by
  simp only [UScalar.cast, UScalar.val, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rfl

theorem remove_spec (s : RollingAdler32) (n : Usize) (x : U8) (hs : valid s) :
    ∃ r, s.remove n x = .ok r ∧
      observe r = Adler32Spec.remove (observe s) n.val x.val := by
  obtain ⟨ha, hb⟩ := hs
  have hx : x.val ≤ 255 := by scalar_tac
  let x32 := core.convert.num.FromU32U8.from x
  have hx32 : x32.val = x.val := core.convert.num.FromU32U8.from_val_eq x
  obtain ⟨a1, ha1, hva1⟩ := u32_add_ok s.a BASE (by rw [base_val]; omega)
  obtain ⟨a2, ha2, hva2⟩ := u32_sub_ok a1 x32 (by rw [hva1, base_val, hx32]; omega)
  obtain ⟨a3, ha3, hva3⟩ := u32_mod_base_ok a2
  obtain ⟨b1, hb1, hvb1⟩ := u32_add_ok s.b BASE (by rw [base_val]; omega)
  obtain ⟨b2, hb2, hvb2⟩ := u32_sub_ok b1 1#u32 (by
    rw [hvb1, base_val]
    scalar_tac)
  let offset := core.num.U32.wrapping_sub BASE (UScalar.cast .U32 n)
  let product := core.num.U32.wrapping_mul offset x32
  let sum := core.num.U32.wrapping_add b2 product
  obtain ⟨b3, hb3, hvb3⟩ := u32_mod_base_ok sum
  refine ⟨⟨a3, b3⟩, ?_, ?_⟩
  · simp only [RollingAdler32.remove, lift, bind_ok,
      ha1, ha2, ha3, hb1, hb2, hb3, sum, product, offset, x32]
  · have hsize : UScalar.size .U32 = 4294967296 := by simp [UScalar.size_def]
    simp only [observe, Adler32Spec.remove, Adler32Spec.base, Adler32Spec.word, hva3, hvb3,
      hva2, hva1, hvb2, hvb1, base_val, hx32, sum, product, offset,
      core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_mul_val_eq,
      core.num.U32.wrapping_add_val_eq, remove_cast_val, hsize]
    have hn : n.val % 4294967296 ≤ 4294967296 := by omega
    rw [removal_modulo _ _ _ hn]
    rfl

/-- Removing a genuine head byte recovers the independently folded suffix
    when the whole window length is at most the Adler modulus. -/
theorem remove_head_bounded_spec (s : RollingAdler32) (n : Usize) (x : U8)
    (suffix : List Nat) (hs : valid s)
    (hstate : observe s = Adler32Spec.buffer Adler32Spec.initial (x.val :: suffix))
    (hlen : n.val = suffix.length + 1) (hbound : n.val ≤ Adler32Spec.base) :
    ∃ r, s.remove n x = .ok r ∧
      observe r = Adler32Spec.buffer Adler32Spec.initial suffix := by
  obtain ⟨r, hr, hresult⟩ := remove_spec s n x hs
  refine ⟨r, hr, ?_⟩
  rw [hresult, hstate, hlen]
  exact Adler32Spec.rolling_bounded x.val suffix (by scalar_tac) (by omega)

/-- State obtained by the independent checksum of 255 followed by 66032 zeros. -/
private theorem large_window_start :
    Adler32Spec.buffer Adler32Spec.initial (255 :: List.replicate 66032 0) =
      (256, 30) := by
  unfold Adler32Spec.buffer
  rw [List.foldl_cons]
  change (List.replicate 66032 0).foldl Adler32Spec.step (256, 256) = _
  rw [Adler32Spec.fold_zeros _ _ _ (by decide) (by decide)]
  decide

theorem remove_large_window_counterexample :
    ∃ r, RollingAdler32.remove ⟨256#u32, 30#u32⟩ 66033#usize 255#u8 = .ok r ∧
      observe r = (1, 736) ∧
      observe r ≠ Adler32Spec.buffer Adler32Spec.initial (List.replicate 66032 0) := by
  have hs : valid (⟨256#u32, 30#u32⟩ : RollingAdler32) := by unfold valid; decide
  obtain ⟨r, hr, hresult⟩ := remove_spec _ 66033#usize 255#u8 hs
  have hconcrete : observe r = (1, 736) := by rw [hresult]; decide
  refine ⟨r, hr, hconcrete, ?_⟩
  rw [hresult]
  have hcounter := Adler32Spec.rolling_counterexample
  unfold Adler32Spec.RollingLaw at hcounter
  rw [large_window_start, List.length_replicate] at hcounter
  exact hcounter

end adler32
