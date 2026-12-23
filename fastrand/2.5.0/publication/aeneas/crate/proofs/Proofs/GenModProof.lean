import Proofs.CoreProof
import Proofs.ExtraProof

open Aeneas Aeneas.Std Result

namespace Fastrand

namespace Spec

def draw32 (seed : Nat) : Nat × Nat := (word32 seed, advance seed)

def draw64 (seed : Nat) : Nat × Nat := (word seed, advance seed)

def draw128 (seed : Nat) : Nat × Nat := (word128 seed, advance (advance seed))

end Spec

/-- Starting with a candidate already drawn, stop at the first acceptable word.
The two state indices are the states after drawing their respective words. -/
inductive AcceptingTail (draw : Nat → Nat × Nat) (base bound : Nat) :
    Nat → Nat → Nat → Nat → Prop where
  | accept {word state} (accepted : base % bound ≤ word * bound % base) :
      AcceptingTail draw base bound word state word state
  | reject {word state finalWord finalState} (rejected : word * bound % base < base % bound)
      (rest : AcceptingTail draw base bound (draw state).1 (draw state).2 finalWord finalState) :
      AcceptingTail draw base bound word state finalWord finalState

/-- A positive-range sampler consumes one initial draw and then tests each candidate. -/
def AcceptingTrace (draw : Nat → Nat × Nat) (base bound seed word state : Nat) : Prop :=
  AcceptingTail draw base bound (draw seed).1 (draw seed).2 word state

private theorem specResult {α : Type} {r : Result α} {p : α → Prop}
    (h : r ⦃ x => p x ⦄) : ∃ x, r = ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [WP.spec_ok] using h⟩
  | vis e k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private abbrev DrawAgrees {ty : UScalarTy} (draw : Nat → Nat × Nat)
    (gen : U64 → Result (UScalar ty × U64)) : Prop :=
  ∀ seed, ∃ out, gen seed = ok out ∧ out.1.val = (draw seed.val).1 ∧
    out.2.val = (draw seed.val).2

private abbrev HighExact {ty : UScalarTy}
    (mulHigh : UScalar ty → UScalar ty → Result (UScalar ty)) : Prop :=
  ∀ r n, ∃ hi, mulHigh r n = ok hi ∧ hi.val = r.val * n.val / UScalar.size ty

private def retryBody {ty : UScalarTy}
    (gen : U64 → Result (UScalar ty × U64))
    (mulHigh : UScalar ty → UScalar ty → Result (UScalar ty)) (n t : UScalar ty)
    (candidate : U64 × UScalar ty × UScalar ty × UScalar ty) :
    Result (ControlFlow (U64 × UScalar ty × UScalar ty × UScalar ty) (UScalar ty × U64)) := do
  let state := candidate.1
  let hi := candidate.2.2.1
  let lo := candidate.2.2.2
  if lo < t then
    let sample ← gen state
    let word := sample.1
    let next := sample.2
    let high ← mulHigh word n
    let low ← lift (UScalar.wrapping_mul word n)
    ok (.cont (next, word, high, low))
  else
    ok (.done (hi, state))

private def sampler {ty : UScalarTy}
    (gen : U64 → Result (UScalar ty × U64))
    (mulHigh : UScalar ty → UScalar ty → Result (UScalar ty))
    (negate : UScalar ty → Result (UScalar ty)) (state : U64) (n : UScalar ty) :
    Result (UScalar ty × U64) := do
  let sample ← gen state
  let word := sample.1
  let next := sample.2
  let hi ← mulHigh word n
  let lo ← lift (UScalar.wrapping_mul word n)
  if lo < n then
    let neg ← negate n
    let threshold ← neg % n
    loop (retryBody gen mulHigh n threshold) (next, word, hi, lo)
  else
    ok (hi, next)

private theorem high_lt_bound {ty : UScalarTy} (r n : UScalar ty) (hn : 0 < n.val) :
    r.val * n.val / UScalar.size ty < n.val := by
  have hSize : 0 < UScalar.size ty := Nat.zero_lt_of_lt r.hSize
  exact (Nat.div_lt_iff_lt_mul hSize).2 (by
    rw [Nat.mul_comm n.val]
    exact Nat.mul_lt_mul_of_pos_right r.hSize hn)

private theorem retry_agrees {ty : UScalarTy} {draw : Nat → Nat × Nat}
    {gen : U64 → Result (UScalar ty × U64)}
    {mulHigh : UScalar ty → UScalar ty → Result (UScalar ty)}
    (hDraw : DrawAgrees draw gen) (hHigh : HighExact mulHigh) (n t : UScalar ty)
    (ht : t.val = UScalar.size ty % n.val) (hn : 0 < n.val)
    {word state finalWord finalState : Nat}
    (trace : AcceptingTail draw (UScalar.size ty) n.val word state finalWord finalState) :
    ∀ (current : U64) (r hi : UScalar ty),
      current.val = state → r.val = word → hi.val = word * n.val / UScalar.size ty →
      ∃ out, loop (retryBody gen mulHigh n t)
        (current, r, hi, UScalar.wrapping_mul r n) = ok out ∧
        out.1.val = finalWord * n.val / UScalar.size ty ∧ out.1.val < n.val ∧
        out.2.val = finalState := by
  induction trace with
  | accept accepted =>
      intro current r hi hCurrent hr hHi
      have hStop : ¬ UScalar.wrapping_mul r n < t := by
        rw [UScalar.lt_equiv, UScalar.wrapping_mul_val_eq, hr, ht]
        exact Nat.not_lt.mpr accepted
      exact ⟨(hi, current), by
        unfold loop
        simp only [retryBody, hStop, ↓reduceIte, bind_ok], hHi,
        by rw [hHi, ← hr]; exact high_lt_bound r n hn, hCurrent⟩
  | reject rejected _ ih =>
      intro current r hi hCurrent hr _
      have hContinue : UScalar.wrapping_mul r n < t := by
        rw [UScalar.lt_equiv, UScalar.wrapping_mul_val_eq, hr, ht]
        exact rejected
      obtain ⟨⟨nextWord, nextState⟩, hGen, hWord, hState⟩ := hDraw current
      obtain ⟨nextHi, hMul, hHi⟩ := hHigh nextWord n
      simp only [hCurrent] at hWord hState
      obtain ⟨out, hLoop, hOut, hBound, hFinal⟩ := ih nextState nextWord nextHi hState hWord
        (hHi.trans (by rw [hWord]))
      refine ⟨out, ?_, hOut, hBound, hFinal⟩
      unfold loop
      simpa only [retryBody, hContinue, ↓reduceIte, hGen, hMul, lift, bind_ok] using hLoop

private theorem sampler_agrees {ty : UScalarTy} {draw : Nat → Nat × Nat}
    {gen : U64 → Result (UScalar ty × U64)}
    {mulHigh : UScalar ty → UScalar ty → Result (UScalar ty)}
    {negate : UScalar ty → Result (UScalar ty)}
    (hDraw : DrawAgrees draw gen) (hHigh : HighExact mulHigh)
    (hNegate : ∀ n, negate n = ok (UScalar.wrapping_sub ⟨0⟩ n))
    (state : U64) (n : UScalar ty) (hn : 0 < n.val) {word finalState : Nat}
    (trace : AcceptingTrace draw (UScalar.size ty) n.val state.val word finalState) :
    ∃ out, sampler gen mulHigh negate state n = ok out ∧
      out.1.val = word * n.val / UScalar.size ty ∧ out.1.val < n.val ∧
      out.2.val = finalState := by
  obtain ⟨⟨r, next⟩, hGen, hr, hNext⟩ := hDraw state
  obtain ⟨hi, hMul, hHi⟩ := hHigh r n
  change r.val = (draw state.val).1 at hr
  change next.val = (draw state.val).2 at hNext
  by_cases hLo : UScalar.wrapping_mul r n < n
  · let neg : UScalar ty := UScalar.wrapping_sub ⟨0⟩ n
    have hNeg : neg.val = UScalar.size ty - n.val := by
      rw [UScalar.wrapping_sub_val_eq, show (⟨0⟩ : UScalar ty).val = 0 by rfl, Nat.zero_add]
      have := n.hSize
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨t, hRem, hT⟩ := specResult (UScalar.rem_spec neg (Nat.ne_of_gt hn))
    change t.val = neg.val % n.val at hT
    have hThreshold : t.val = UScalar.size ty % n.val := by
      have hAdd : UScalar.size ty = (UScalar.size ty - n.val) + n.val := by
        have := n.hSize
        omega
      rw [hT, hNeg, ← Nat.add_mod_right (UScalar.size ty - n.val) n.val, ← hAdd]
    obtain ⟨out, hLoop, hOut, hBound, hFinal⟩ := retry_agrees hDraw hHigh n t hThreshold hn
      trace next r hi hNext hr (hHi.trans (by rw [hr]))
    refine ⟨out, ?_, hOut, hBound, hFinal⟩
    have hNegResult : negate n = ok neg := hNegate n
    simpa only [sampler, hGen, hMul, lift, bind_ok, Prod.fst, Prod.snd, hLo, ↓reduceIte, hNegResult, hRem] using hLoop
  · have hStop : UScalar.size ty % n.val ≤ (draw state.val).1 * n.val % UScalar.size ty := by
      have hPos := Nat.mod_lt (UScalar.size ty) hn
      rw [UScalar.lt_equiv, UScalar.wrapping_mul_val_eq, hr] at hLo
      omega
    unfold AcceptingTrace at trace
    cases trace with
    | accept _ =>
        refine ⟨(hi, next), ?_, hHi.trans (by rw [hr]), hHi ▸ high_lt_bound r n hn, hNext⟩
        simp only [sampler, hGen, hMul, lift, bind_ok, hLo, ↓reduceIte]
    | reject hReject _ =>
        exact (Nat.not_lt.mpr hStop hReject).elim

private theorem sampler_zero {ty : UScalarTy} {draw : Nat → Nat × Nat}
    {gen : U64 → Result (UScalar ty × U64)}
    {mulHigh : UScalar ty → UScalar ty → Result (UScalar ty)}
    {negate : UScalar ty → Result (UScalar ty)}
    (hDraw : DrawAgrees draw gen) (hHigh : HighExact mulHigh) (state : U64) (n : UScalar ty)
    (hn : n.val = 0) :
    ∃ out, sampler gen mulHigh negate state n = ok out ∧ out.1.val = 0 ∧
      out.2.val = (draw state.val).2 := by
  obtain ⟨⟨r, next⟩, hGen, _, hNext⟩ := hDraw state
  obtain ⟨hi, hMul, hHi⟩ := hHigh r n
  have hStop : ¬ UScalar.wrapping_mul r n < n := by
    rw [UScalar.lt_equiv, hn]
    exact Nat.not_lt_zero _
  refine ⟨(hi, next), ?_, by simpa only [hn, Nat.mul_zero, Nat.zero_div] using hHi, hNext⟩
  simp only [sampler, hGen, hMul, lift, bind_ok, hStop, ↓reduceIte]

private theorem gen_mod_u32_unfold (state : U64) (n : U32) :
    fastrand.Rng.gen_mod_u32 state n =
      sampler fastrand.Rng.gen_u32 fastrand.mul_high_u32
        fastrand.core.num.U32.wrapping_neg state n := by
  rfl

/-- If a finite trace reaches an accepted 32-bit draw, the original sampler
returns that draw's high product and the state immediately after it. -/
theorem gen_mod_u32_trace (state : U64) (n : U32) (hn : 0 < n.val)
    {word finalState : Nat}
    (trace : AcceptingTrace Spec.draw32 (2^32) n.val state.val word finalState) :
    ∃ out, fastrand.Rng.gen_mod_u32 state n = ok out ∧
      out.1.val = word * n.val / 2^32 ∧ out.1.val < n.val ∧ out.2.val = finalState := by
  rw [gen_mod_u32_unfold]
  have trace' : AcceptingTrace Spec.draw32 (UScalar.size .U32)
      n.val state.val word finalState := by
    simpa only [UScalar.size_def, UScalarTy.numBits] using trace
  have high : HighExact fastrand.mul_high_u32 := by
    simpa only [HighExact, UScalar.size_def, UScalarTy.numBits] using mul_high_u32_exact
  simpa only [UScalar.size_def, UScalarTy.numBits] using
    sampler_agrees (negate := fastrand.core.num.U32.wrapping_neg)
      fastrand.gen_u32_spec high (fun _ => rfl) state n hn trace'

/-- The private zero-bound call returns zero after exactly one 32-bit draw. -/
theorem gen_mod_u32_zero (state : U64) :
    ∃ out, fastrand.Rng.gen_mod_u32 state 0#u32 = ok out ∧
      out.1.val = 0 ∧ out.2.val = (Spec.draw32 state.val).2 := by
  rw [gen_mod_u32_unfold]
  have high : HighExact fastrand.mul_high_u32 := by
    simpa only [HighExact, UScalar.size_def, UScalarTy.numBits] using mul_high_u32_exact
  exact sampler_zero (draw := Spec.draw32) fastrand.gen_u32_spec high state 0#u32 rfl

private theorem gen_mod_u64_unfold (state : U64) (n : U64) :
    fastrand.Rng.gen_mod_u64 state n =
      sampler fastrand.Rng.gen_u64 fastrand.mul_high_u64
        fastrand.core.num.U64.wrapping_neg state n := by
  rfl

/-- If a finite trace reaches an accepted 64-bit draw, the original sampler
returns that draw's high product and the state immediately after it. -/
theorem gen_mod_u64_trace (state : U64) (n : U64) (hn : 0 < n.val)
    {word finalState : Nat}
    (trace : AcceptingTrace Spec.draw64 (2^64) n.val state.val word finalState) :
    ∃ out, fastrand.Rng.gen_mod_u64 state n = ok out ∧
      out.1.val = word * n.val / 2^64 ∧ out.1.val < n.val ∧ out.2.val = finalState := by
  rw [gen_mod_u64_unfold]
  have trace' : AcceptingTrace Spec.draw64 (UScalar.size .U64)
      n.val state.val word finalState := by
    simpa only [UScalar.size_def, UScalarTy.numBits] using trace
  have high : HighExact fastrand.mul_high_u64 := by
    simpa only [HighExact, UScalar.size_def, UScalarTy.numBits] using mul_high_u64_exact
  simpa only [UScalar.size_def, UScalarTy.numBits] using
    sampler_agrees (negate := fastrand.core.num.U64.wrapping_neg)
      fastrand.gen_u64_spec high (fun _ => rfl) state n hn trace'

/-- The private zero-bound call returns zero after exactly one 64-bit draw. -/
theorem gen_mod_u64_zero (state : U64) :
    ∃ out, fastrand.Rng.gen_mod_u64 state 0#u64 = ok out ∧
      out.1.val = 0 ∧ out.2.val = (Spec.draw64 state.val).2 := by
  rw [gen_mod_u64_unfold]
  have high : HighExact fastrand.mul_high_u64 := by
    simpa only [HighExact, UScalar.size_def, UScalarTy.numBits] using mul_high_u64_exact
  exact sampler_zero (draw := Spec.draw64) fastrand.gen_u64_spec high state 0#u64 rfl

private theorem gen_mod_u128_unfold (state : U64) (n : U128) :
    fastrand.Rng.gen_mod_u128 state n =
      sampler fastrand.Rng.gen_u128 fastrand.mul_high_u128
        fastrand.core.num.U128.wrapping_neg state n := by
  rfl

/-- If a finite trace reaches an accepted 128-bit draw, the original sampler
returns that draw's high product and the state immediately after it. -/
theorem gen_mod_u128_trace (state : U64) (n : U128) (hn : 0 < n.val)
    {word finalState : Nat}
    (trace : AcceptingTrace Spec.draw128 (2^128) n.val state.val word finalState) :
    ∃ out, fastrand.Rng.gen_mod_u128 state n = ok out ∧
      out.1.val = word * n.val / 2^128 ∧ out.1.val < n.val ∧ out.2.val = finalState := by
  rw [gen_mod_u128_unfold]
  have trace' : AcceptingTrace Spec.draw128 (UScalar.size .U128)
      n.val state.val word finalState := by
    simpa only [UScalar.size_def, UScalarTy.numBits] using trace
  have high : HighExact fastrand.mul_high_u128 := by
    simpa only [HighExact, UScalar.size_def, UScalarTy.numBits] using mul_high_u128_exact
  simpa only [UScalar.size_def, UScalarTy.numBits] using
    sampler_agrees (negate := fastrand.core.num.U128.wrapping_neg)
      fastrand.gen_u128_spec high (fun _ => rfl) state n hn trace'

/-- The private zero-bound call returns zero after exactly one 128-bit draw. -/
theorem gen_mod_u128_zero (state : U64) :
    ∃ out, fastrand.Rng.gen_mod_u128 state 0#u128 = ok out ∧
      out.1.val = 0 ∧ out.2.val = (Spec.draw128 state.val).2 := by
  rw [gen_mod_u128_unfold]
  have high : HighExact fastrand.mul_high_u128 := by
    simpa only [HighExact, UScalar.size_def, UScalarTy.numBits] using mul_high_u128_exact
  exact sampler_zero (draw := Spec.draw128) fastrand.gen_u128_spec high state 0#u128 rfl

end Fastrand
