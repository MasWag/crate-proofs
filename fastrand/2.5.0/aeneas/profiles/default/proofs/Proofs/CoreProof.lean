import FastrandCore
import CoreSpec

open Aeneas Aeneas.Std Result

namespace fastrand

open Fastrand.Spec

set_option maxRecDepth 2048

private theorem specResult {α : Type} {r : Result α} {p : α → Prop}
    (h : r ⦃ x => p x ⦄) : ∃ x, r = ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [WP.spec_ok] using h⟩
  | vis e k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem widen_mul_bound (x y : U64) :
    (core.convert.num.FromU128U64.from x).val *
      (core.convert.num.FromU128U64.from y).val ≤ U128.max := by
  rw [core.convert.num.FromU128U64.from_val_eq,
      core.convert.num.FromU128U64.from_val_eq]
  exact Nat.le_trans (Nat.mul_le_mul (U64.le_max x) (U64.le_max y)) (by
    rw [U128.max_eq]
    decide)

private theorem cast_high64_value (t : U128) :
    (UScalar.cast .U64 (⟨t.bv >>> 64⟩ : U128)).val = t.val / 2^64 := by
  have hshift : (⟨t.bv >>> 64⟩ : U128).val = t.val / 2^64 := by
    exact Nat.shiftRight_eq_div_pow t.val 64
  have hbound : t.val / 2^64 < 2^64 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : Nat)^64)).2
    exact t.bv.isLt
  rw [UScalar.cast_val_eq, hshift]
  exact Nat.mod_eq_of_lt hbound

private theorem join64_value (hi lo : U64) :
    ((⟨(core.convert.num.FromU128U64.from hi).bv <<< 64⟩ : U128) |||
      core.convert.num.FromU128U64.from lo).val = hi.val * 2^64 + lo.val := by
  rw [UScalar.val_or, core.convert.num.FromU128U64.from_val_eq]
  change ((core.convert.num.FromU128U64.from hi).bv <<< 64).toNat ||| lo.val = _
  rw [BitVec.toNat_shiftLeft]
  change ((core.convert.num.FromU128U64.from hi).val <<< 64) % 2^128 ||| lo.val = _
  rw [core.convert.num.FromU128U64.from_val_eq]
  have hbounded : hi.val <<< 64 < 2^128 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right (show hi.val < 2^64 from hi.bv.isLt) (by decide)
  have hlo : lo.val < 2^64 := lo.bv.isLt
  rw [Nat.mod_eq_of_lt hbounded, ← Nat.shiftLeft_add_eq_or_of_lt hlo hi.val,
      Nat.shiftLeft_eq]

/-- Every input state advances by one Weyl increment and returns the folded wide product. -/
theorem gen_u64_spec (self : Rng) :
    ∃ out, Rng.gen_u64 self = ok out ∧
      out.1.val = word self.val ∧ out.2.val = advance self.val := by
  let s := core.num.U64.wrapping_add self Rng.gen_u64.WY_CONST_0
  let mixed := s ^^^ Rng.gen_u64.WY_CONST_1
  let a := core.convert.num.FromU128U64.from s
  let b := core.convert.num.FromU128U64.from mixed
  have hs : s.val = advance self.val := by
    rw [show s = core.num.U64.wrapping_add self Rng.gen_u64.WY_CONST_0 from rfl,
      core.num.U64.wrapping_add_val_eq, Rng.gen_u64.WY_CONST_0, UScalar.size_def]
    rfl
  have hmixed : mixed.val = advance self.val ^^^ 0x8bb84b93962eacc9 := by
    rw [show mixed = s ^^^ Rng.gen_u64.WY_CONST_1 from rfl,
      UScalar.val_xor, hs, Rng.gen_u64.WY_CONST_1]
    rfl
  obtain ⟨t, hmul, ht⟩ := specResult
    (U128.mul_spec (x := a) (y := b) (widen_mul_bound s mixed))
  have htproduct : t.val = product self.val := by
    change t.val = a.val * b.val at ht
    simpa only [a, b, core.convert.num.FromU128U64.from_val_eq, hs, hmixed, product] using ht
  let upper : U128 := ⟨t.bv >>> 64⟩
  have hshift : (t >>> 64#i32) = ok upper := rfl
  refine ⟨(UScalar.cast .U64 t ^^^ UScalar.cast .U64 upper, s), ?_, ?_, hs⟩
  · unfold Rng.gen_u64
    simp only [lift, bind_ok]
    change Std.bind (a * b) (fun t => Std.bind (t >>> 64#i32) (fun shifted =>
      ok (UScalar.cast .U64 t ^^^ UScalar.cast .U64 shifted, s))) = _
    simp only [hmul, bind_ok, hshift]
  · change (UScalar.cast .U64 t ^^^ UScalar.cast .U64 upper).val = _
    rw [UScalar.val_xor, UScalar.cast_val_eq .U64 t, cast_high64_value, htproduct]
    rfl

/-- The 32-bit output is the low half of one draw and consumes one Weyl increment. -/
theorem gen_u32_spec (self : Rng) :
    ∃ out, Rng.gen_u32 self = ok out ∧
      out.1.val = word32 self.val ∧ out.2.val = advance self.val := by
  obtain ⟨⟨w, next⟩, hw, hwval, hnext⟩ := gen_u64_spec self
  refine ⟨(UScalar.cast .U32 w, next), ?_, ?_, hnext⟩
  · simp only [Rng.gen_u32, hw, bind_ok, lift]
    rfl
  · change (UScalar.cast .U32 w).val = _
    rw [UScalar.cast_val_eq, show w.val = word self.val from hwval]
    rfl

/-- The 128-bit output places the first draw above the second and consumes two increments. -/
theorem gen_u128_spec (self : Rng) :
    ∃ out, Rng.gen_u128 self = ok out ∧
      out.1.val = word128 self.val ∧ out.2.val = advance (advance self.val) := by
  obtain ⟨⟨hi, next⟩, hhi, hhival, hnext⟩ := gen_u64_spec self
  obtain ⟨⟨lo, final⟩, hlo, hloval, hfinal⟩ := gen_u64_spec next
  let shifted : U128 := ⟨(core.convert.num.FromU128U64.from hi).bv <<< 64⟩
  have hshift : (core.convert.num.FromU128U64.from hi <<< 64#i32) = ok shifted := rfl
  change next.val = advance self.val at hnext
  refine ⟨(shifted ||| core.convert.num.FromU128U64.from lo, final), ?_, ?_, ?_⟩
  · simp only [Rng.gen_u128, hhi, bind_ok, lift]
    change Std.bind (core.convert.num.FromU128U64.from hi <<< 64#i32)
      (fun high => Std.bind (Rng.gen_u64 next) (fun (low, result) =>
        ok (high ||| core.convert.num.FromU128U64.from low, result))) = _
    simp only [hshift, bind_ok, hlo]
  · change (shifted ||| core.convert.num.FromU128U64.from lo).val = _
    rw [join64_value, show hi.val = word self.val from hhival,
      show lo.val = word next.val from hloval, hnext]
    rfl
  · change final.val = _
    rwa [← hnext]

theorem with_seed_spec (seed : U64) : Rng.with_seed seed = ok seed := rfl

theorem clone_spec (self : Rng) : Rng.Insts.CoreCloneClone.clone self = ok self := rfl

theorem seed_spec (self : Rng) (seed : U64) : Rng.seed self seed = ok seed := rfl

theorem get_seed_spec (self : Rng) : Rng.get_seed self = ok self := rfl

/-- Equality compares the complete stored seeds. -/
theorem eq_spec (self other : Rng) :
    ∃ out, Rng.Insts.CoreCmpPartialEqRng.eq self other = ok out ∧
      (out = true ↔ self.val = other.val) := by
  refine ⟨decide (self = other), rfl, ?_⟩
  rw [decide_eq_true_eq]
  exact ⟨congrArg UScalar.val, UScalar.eq_imp _ _⟩

/-- Fork seeds the child from one output and retains the corresponding next parent state. -/
theorem fork_spec (self : Rng) :
    ∃ out, Rng.fork self = ok out ∧
      out.1.val = word self.val ∧ out.2.val = advance self.val := by
  obtain ⟨⟨w, next⟩, hw, hwval, hnext⟩ := gen_u64_spec self
  refine ⟨(w, next), ?_, hwval, hnext⟩
  simp only [Rng.fork, hw, bind_ok, with_seed_spec]
  rfl

/-- This seed makes the parent and child have identical states immediately after a fork. -/
theorem fork_equal_states : Rng.fork 0xd2ca72335593875b#u64 = ok (0#u64, 0#u64) := by
  obtain ⟨⟨child, parent⟩, hf, hc, hp⟩ := fork_spec 0xd2ca72335593875b#u64
  have hc0 : child = 0#u64 := UScalar.eq_imp _ _ (hc.trans (by decide))
  have hp0 : parent = 0#u64 := UScalar.eq_imp _ _ (hp.trans (by decide))
  simpa only [hc0, hp0] using hf

/-- Repeatedly invokes the extracted generator and retains the state after each draw. -/
def gen_u64_trace : Nat → Rng → Result (List (U64 × Rng) × Rng)
  | 0, self => ok ([], self)
  | n + 1, self =>
    Std.bind (Rng.gen_u64 self) fun draw =>
      Std.bind (gen_u64_trace n draw.2) fun rest =>
        ok (draw :: rest.1, rest.2)

theorem stateAt_succ (s i : Nat) : stateAt s (i + 1) = advance (stateAt s i) := by
  unfold stateAt advance
  rw [Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

private theorem gen_u64_trace_from (n : Nat) (self : Rng) (s i : Nat)
    (hself : self.val = stateAt s i) :
    ∃ out, gen_u64_trace n self = ok out ∧
      out.1.map (fun draw => (draw.1.val, draw.2.val)) =
        (List.range' i n).map (fun j => (wordAt s j, stateAt s (j + 1))) ∧
      out.2.val = stateAt s (i + n) := by
  induction n generalizing self i with
  | zero => exact ⟨([], self), rfl, rfl, hself⟩
  | succ n ih =>
    obtain ⟨⟨w, next⟩, hw, hwval, hnext⟩ := gen_u64_spec self
    have hstep : next.val = stateAt s (i + 1) := by
      change next.val = advance self.val at hnext
      rwa [hself, ← stateAt_succ] at hnext
    obtain ⟨⟨draws, final⟩, hdraws, hvalues, hfinal⟩ := ih next (i + 1) hstep
    refine ⟨((w, next) :: draws, final), ?_, ?_, ?_⟩
    · simp only [gen_u64_trace, hw, bind_ok, hdraws]
    · change w.val = word self.val at hwval
      change draws.map (fun draw => (draw.1.val, draw.2.val)) = _ at hvalues
      simp only [List.map_cons, List.range'_succ, hwval, hself, hstep, hvalues, wordAt]
    · change final.val = _ at hfinal ⊢
      rw [hfinal, show i + 1 + n = i + (n + 1) by omega]

/-- The finite trace succeeds and matches the closed-form state and output at every index. -/
theorem gen_u64_trace_spec (self : Rng) (n : Nat) :
    ∃ out, gen_u64_trace n self = ok out ∧
      out.1.map (fun draw => (draw.1.val, draw.2.val)) =
        (List.range n).map (fun i => (wordAt self.val i, stateAt self.val (i + 1))) ∧
      out.2.val = stateAt self.val n := by
  have hself : self.val = stateAt self.val 0 := by
    simp only [stateAt, Nat.zero_mul, Nat.add_zero]
    exact (Nat.mod_eq_of_lt self.bv.isLt).symm
  simpa only [List.range_eq_range', Nat.zero_add] using gen_u64_trace_from n self self.val 0 hself

/-- The witness fork has identical successful finite traces for every number of draws. -/
theorem fork_equal_streams (n : Nat) :
    ∃ out, Std.bind (Rng.fork 0xd2ca72335593875b#u64) (fun (child, parent) =>
      Std.bind (gen_u64_trace n child) fun childTrace =>
        Std.bind (gen_u64_trace n parent) fun parentTrace =>
          ok (childTrace, parentTrace)) = ok (out, out) := by
  obtain ⟨out, htrace, _, _⟩ := gen_u64_trace_spec 0#u64 n
  exact ⟨out, by simp only [fork_equal_states, bind_ok, htrace]⟩

end fastrand
