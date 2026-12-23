import Proofs.Basic

open Aeneas.Std
open Adler32Spec

namespace adler32

theorem from_value_spec (sum : U32) :
    ∃ out, RollingAdler32.from_value sum = .ok out ∧ observe out = unpack sum.val ∧ valid out := by
  have hshift : (sum >>> 16#i32) = Result.ok (⟨sum.bv >>> 16⟩ : U32) := by rfl
  simp only [RollingAdler32.from_value, lift, bind_ok, hshift]
  have ha : (sum &&& 65535#u32).val = sum.val % 65536 := by
    change (sum.bv &&& 65535#32).toNat = _
    rw [BitVec.toNat_and]
    change (sum.val &&& (2^16 - 1)) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have hb : (⟨sum.bv >>> 16⟩ : U32).val = sum.val / 65536 := by
    change (sum.bv >>> 16).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hsum := U32.lt_succ_max sum
  exact ⟨_, rfl, by simp [observe, unpack, ha, hb], by unfold valid; simp only [ha, hb]; omega⟩

theorem new_spec :
    RollingAdler32.new = .ok ⟨1#u32, 0#u32⟩ := by
  obtain ⟨s, hs, hv, _⟩ := from_value_spec 1#u32
  unfold RollingAdler32.new
  rw [hs]
  change (s.a.val, s.b.val) = (1, 0) at hv
  cases s
  simp only [Prod.mk.injEq] at hv
  congr 1
  exact RollingAdler32.mk.injEq .. |>.mpr
    ⟨UScalar.eq_imp _ _ hv.1, UScalar.eq_imp _ _ hv.2⟩

theorem hash_spec (s : RollingAdler32) (hs : valid s) :
    ∃ out, RollingAdler32.hash s = .ok out ∧ out.val = pack (observe s) := by
  have hshift : (s.b <<< 16#i32) = Result.ok (⟨s.b.bv <<< 16⟩ : U32) := by rfl
  simp only [RollingAdler32.hash, hshift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨ha, hb⟩ := hs
  change ((s.b.bv <<< 16 ||| s.a.bv).toNat) = s.a.val + 65536 * s.b.val
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  have hprod : s.b.val <<< 16 < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  change s.b.val <<< 16 % 2^32 ||| s.a.val = _
  rw [Nat.mod_eq_of_lt hprod]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by omega : s.a.val < 2^16) s.b.val]
  rw [Nat.shiftLeft_eq]
  omega

theorem hash_from_value (sum : U32) :
    (do let s ← RollingAdler32.from_value sum; RollingAdler32.hash s) = Result.ok sum := by
  obtain ⟨out, hout, hv, hs⟩ := from_value_spec sum
  obtain ⟨x, hx, hxv⟩ := hash_spec out hs
  simp only [hout, bind_ok, hx, Result.ok.injEq]
  apply UScalar.eq_imp
  rw [hxv, hv]
  unfold pack unpack
  omega

end adler32
