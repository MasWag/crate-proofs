import PhfShared

open Aeneas Aeneas.Std phf_shared
namespace PhfProofs

@[step]
theorem displace_spec (f1 f2 d1 d2 : U32) :
    displace f1 f2 d1 d2 ⦃ result =>
      result.val = (d2.val + d1.val * f1.val + f2.val) % 2 ^ 32 ⦄ := by
  unfold displace
    phf_shared.core.num.wrapping.WrappingU32.Insts.CoreOpsArithMulWrappingU32WrappingU32.mul
    phf_shared.core.num.wrapping.WrappingU32.Insts.CoreOpsArithAddWrappingU32WrappingU32.add
  simp [Aeneas.Std.lift, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_comm, U32.size, U32.numBits]

@[step]
theorem fast_reduct32_spec (x limit : U32) :
    ptrhash.fast_reduct32 x limit ⦃ result =>
      result.val = x.val * limit.val / 2 ^ 32 ∧
      (0 < limit.val → result.val < limit.val) ⦄ := by
  have hx : x.val < 2 ^ 32 := by scalar_tac
  have hl : limit.val < 2 ^ 32 := by scalar_tac
  have hmul : x.val * limit.val < 2 ^ 64 := by
    calc
      x.val * limit.val ≤ 2 ^ 32 * limit.val := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hl (by decide)
      _ = 2 ^ 64 := by decide
  have hdiv : x.val * limit.val / 2 ^ 32 < 2 ^ 32 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa using hmul)
  unfold ptrhash.fast_reduct32
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok]
  step*
  have hcastx := U32.cast_U64_val_eq x
  have hcastl := U32.cast_U64_val_eq limit
  simp_all [UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]
  intro hp
  rw [Nat.mod_eq_of_lt hdiv]
  exact (Nat.div_lt_iff_lt_mul (show 0 < 4294967296 by decide)).2 (by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hx hp)

@[step]
theorem hash_pilot_spec (seed : U64) (pilot : U8) :
    ptrhash.hash_pilot seed pilot ⦃ result =>
      result.val = (5871781006564002453 * (seed.val ^^^ pilot.val)) % 2 ^ 64 ⦄ := by
  unfold ptrhash.hash_pilot
  have hcast : core.convert.num.FromU64U8.from pilot = UScalar.cast .U64 pilot := rfl
  simp [Aeneas.Std.lift, ptrhash.hash_pilot.C, hcast, U64.size, U64.numBits]

theorem get_index_spec (hashes : Hashes) (disps : Slice (U32 × U32)) (len : Usize)
    (tableValid : 0 < disps.length ∧ disps.length < 2 ^ 32)
    (lenValid : 0 < len.val ∧ len.val < 2 ^ 32) :
    get_index hashes disps len ⦃ result =>
      ∃ d1 d2, disps.val[hashes.g.val % disps.length]? = some (d1, d2) ∧
      result.val = (((d2.val + hashes.f1.val * d1.val + hashes.f2.val) % 2 ^ 32) % len.val) ∧
      result.val < len.val ⦄ := by
  have ht : (UScalar.cast .U32 disps.len).val = disps.length := by
    simpa [Slice.len] using UScalar.cast_val_mod_pow_of_inBounds_eq .U32 disps.len tableValid.2
  have hl : (UScalar.cast .U32 len).val = len.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 len lenValid.2
  unfold get_index
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok]
  step as ⟨bucket, hbucket⟩
  have hv : (UScalar.cast .Usize bucket).val = hashes.g.val % disps.length := by
    rw [U32.cast_Usize_val_eq, hbucket, ht]
  have hb : (UScalar.cast .Usize bucket).val < disps.length := by
    rw [hv]
    exact Nat.mod_lt _ tableValid.1
  step as ⟨pair, hpair⟩
  rcases pair with ⟨d1, d2⟩
  step as ⟨displaced, hd⟩
  step as ⟨result, hr⟩
  refine ⟨d1, d2, ?_, ?_, ?_⟩
  · rw [← hv]
    exact (List.getElem?_eq_some_iff).2 ⟨hb, hpair.symm⟩
  · simp [hr, hl, hd, Nat.mul_comm]
  · rw [hr, hl]
    exact Nat.mod_lt _ lenValid.1


@[step]
private theorem low_spec (x : U64) :
    ptrhash.low x ⦃ out => out.val = x.val % 2 ^ 32 ⦄ := by
  simp [ptrhash.low, UScalar.cast_val_eq]

@[step]
private theorem high_spec (x : U64) :
    ptrhash.high x ⦃ out => out.val = x.val / 2 ^ 32 ⦄ := by
  have h : x.val / 2 ^ 32 < 2 ^ 32 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).2
    scalar_tac
  unfold ptrhash.high
  step*

theorem ptr_get_index_spec (seed hash : U64) (pilots : Slice U8) (remap : Slice U32)
    (len : Usize)
    (pilotsValid : 0 < pilots.length ∧ pilots.length < 2 ^ 32)
    (slotsValid : 0 < len.val + remap.length ∧ len.val + remap.length < 2 ^ 32)
    (remapValid : ∀ x ∈ remap.val, x.val < len.val) :
    ptrhash.get_index seed hash pilots remap len ⦃ result => result.val < len.val ⦄ := by
  have hp : (UScalar.cast .U32 pilots.len).val = pilots.length :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 pilots.len pilotsValid.2
  unfold ptrhash.get_index
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok]
  step as ⟨slots, hslots⟩
  have ht : (UScalar.cast .U32 slots).val = len.val + remap.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq, hslots]
    · rfl
    · simpa [hslots] using slotsValid.2
  step as ⟨lo, hlo⟩
  step as ⟨bucket, hbucket, hbucketBound⟩
  have hb : bucket.val < pilots.length := by
    apply lt_of_lt_of_eq (hbucketBound (hp ▸ pilotsValid.1)) hp
  have hi : (UScalar.cast .Usize bucket).val < pilots.length := by
    simpa [U32.cast_Usize_val_eq] using hb
  step as ⟨pilot, hpilot⟩
  step as ⟨pilotHash, hpilotHash⟩
  step as ⟨hiHash, hhiHash⟩
  step as ⟨hiPilotHash, hhiPilotHash⟩
  step as ⟨loPilotHash, hloPilotHash⟩
  step as ⟨slot, hslot, hslotBound⟩
  have hs : slot.val < len.val + remap.length := by
    apply lt_of_lt_of_eq (hslotBound (ht ▸ slotsValid.1)) ht
  split
  · rename_i h
    have hval : slot.val < len.val := by scalar_tac
    simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hval, U32.cast_Usize_val_eq]
    scalar_tac
  · rename_i h
    have hval : len.val ≤ slot.val := by scalar_tac
    step as ⟨index, hindex⟩
    step as ⟨result, hresult⟩
    apply remapValid result
    rw [hresult]
    exact List.getElem_mem _

end PhfProofs
