import Proofs.GenModProof

open Aeneas Aeneas.Std Result

namespace Fastrand

open Spec

/-- The rejection threshold is too short to contain the residues of both consecutive words. -/
theorem consecutive_has_accepted (base bound word : Nat) (hpos : 0 < bound)
    (hbound : bound < base) :
    base % bound ≤ word * bound % base ∨
      base % bound ≤ (word + 1) * bound % base := by
  let low := word * bound % base
  have hlo : low < base := Nat.mod_lt _ (by omega)
  have hnext : (word + 1) * bound % base = (low + bound) % base := by
    rw [Nat.succ_mul, Nat.mod_add_mod]
  have hthreshold : base % bound < bound := Nat.mod_lt _ hpos
  have hthreshold' : base % bound ≤ base - bound := by
    rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hbound)]
    exact Nat.mod_le _ _
  rw [hnext]
  by_cases hwrap : low + bound < base
  · right
    rw [Nat.mod_eq_of_lt hwrap]
    omega
  · left
    omega

theorem orbit_step (s i : Nat) :
    advance (stateAt s i) = stateAt s (i + 1) :=
  (fastrand.stateAt_succ s i).symm

/-- The modular inverse gives an index in one Weyl period for every 64-bit seed. -/
theorem stateAt_reaches (s target : Nat) (hs : s < 2^64) (ht : target < 2^64) :
    ∃ i < 2^64, stateAt s i = target := by
  let delta := 2^64 + target - s
  let inverse := 0x32e25c49d2beaf2d
  let increment := 0x2d358dccaa6c78a5
  have hinv : Nat.ModEq (2^64) (inverse * increment) 1 := by decide
  have hmul := (hinv.mul_left delta).add_left s
  have hsum : s + delta = 2^64 + target := by dsimp [delta]; omega
  refine ⟨(inverse * delta) % 2^64, Nat.mod_lt _ (by decide), ?_⟩
  calc
    stateAt s ((inverse * delta) % 2^64) = stateAt s (inverse * delta) := by
      unfold stateAt
      rw [← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
    stateAt s (inverse * delta) = (s + delta * (inverse * increment)) % 2^64 := by
      unfold stateAt
      rw [Nat.mul_comm inverse delta, Nat.mul_assoc]
    _ = (s + delta * 1) % 2^64 := hmul
    _ = target := by rw [Nat.mul_one, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- Given an accepted draw anywhere on a deterministic orbit, its prefix has a first acceptance. -/
theorem accepting_trace_from_index (draw : Nat → Nat × Nat) (base bound : Nat)
    (orbit : Nat → Nat) (hstep : ∀ j, (draw (orbit j)).2 = orbit (j + 1))
    (steps i : Nat) (ha : base % bound ≤ (draw (orbit (i + steps))).1 * bound % base) :
    ∃ word finalState, AcceptingTrace draw base bound (orbit i) word finalState := by
  induction steps generalizing i with
  | zero => exact ⟨_, _, AcceptingTail.accept ha⟩
  | succ steps ih =>
    by_cases hfirst : base % bound ≤ (draw (orbit i)).1 * bound % base
    · exact ⟨_, _, AcceptingTail.accept hfirst⟩
    · have hidx : i + 1 + steps = i + (steps + 1) := by omega
      obtain ⟨word, finalState, hrest⟩ := ih (i + 1) (hidx ▸ ha)
      refine ⟨word, finalState, AcceptingTail.reject (Nat.lt_of_not_ge hfirst) ?_⟩
      rw [hstep]
      exact hrest

private theorem has_trace_from_consecutive_words (draw : Nat → Nat × Nat)
    (hstep : ∀ s, (draw s).2 = advance s) (base bound s first second word : Nat)
    (hs : s < 2^64) (hfirst : first < 2^64) (hsecond : second < 2^64)
    (hwfirst : (draw first).1 = word) (hwsecond : (draw second).1 = word + 1)
    (hpos : 0 < bound) (hbound : bound < base) :
    ∃ finalWord finalState, AcceptingTrace draw base bound s finalWord finalState := by
  have hinit : stateAt s 0 = s := by
    simpa only [stateAt, Nat.zero_mul, Nat.add_zero] using Nat.mod_eq_of_lt hs
  suffices ∃ i, base % bound ≤ (draw (stateAt s i)).1 * bound % base by
    obtain ⟨i, hi⟩ := this
    rw [← hinit]
    exact accepting_trace_from_index draw base bound (stateAt s)
      (fun j => (hstep _).trans (orbit_step s j)) i 0 (by simpa only [Nat.zero_add] using hi)
  rcases consecutive_has_accepted base bound word hpos hbound with ha | ha
  · obtain ⟨i, _, hi⟩ := stateAt_reaches s first hs hfirst
    exact ⟨i, by simpa only [hi, hwfirst] using ha⟩
  · obtain ⟨i, _, hi⟩ := stateAt_reaches s second hs hsecond
    exact ⟨i, by simpa only [hi, hwsecond] using ha⟩

/-- Two concrete seeds yield consecutive 32-bit outputs. The state orbit reaches both seeds. -/
theorem gen_mod_u32_has_trace (s bound : Nat) (hs : s < 2^64)
    (hpos : 0 < bound) (hbound : bound < 2^32) :
    ∃ word finalState, AcceptingTrace draw32 (2^32) bound s word finalState :=
  has_trace_from_consecutive_words draw32 (fun _ => rfl) (2^32) bound s
    0xd2ca72335594859d 0xd2ca723355948a49 2916596498 hs
    (by decide) (by decide) (by decide) (by decide) hpos hbound

/-- Two concrete seeds yield consecutive 64-bit outputs. The state orbit reaches both seeds. -/
theorem gen_mod_u64_has_trace (s bound : Nat) (hs : s < 2^64)
    (hpos : 0 < bound) (hbound : bound < 2^64) :
    ∃ word finalState, AcceptingTrace draw64 (2^64) bound s word finalState :=
  has_trace_from_consecutive_words draw64 (fun _ => rfl) (2^64) bound s
    0x40ccd2af12933d6d 0x35dafc55f054ee2e 7564430103162786492 hs
    (by decide) (by decide) (by decide) (by decide) hpos hbound

/-- Every positive 32-bit bound terminates at the first accepted draw and returns its high product. -/
theorem gen_mod_u32_total (s : U64) (n : U32) (hn : 0 < n.val) :
    ∃ out word, fastrand.Rng.gen_mod_u32 s n = ok out ∧
      AcceptingTrace draw32 (2^32) n.val s.val word out.2.val ∧
      out.1.val = word * n.val / 2^32 ∧ out.1.val < n.val := by
  obtain ⟨word, finalState, trace⟩ := gen_mod_u32_has_trace s.val n.val s.bv.isLt hn n.bv.isLt
  obtain ⟨out, hrun, hword, hbound, hstate⟩ := gen_mod_u32_trace s n hn trace
  exact ⟨out, word, hrun, hstate.symm ▸ trace, hword, hbound⟩

/-- Every positive 64-bit bound terminates at the first accepted draw and returns its high product. -/
theorem gen_mod_u64_total (s : U64) (n : U64) (hn : 0 < n.val) :
    ∃ out word, fastrand.Rng.gen_mod_u64 s n = ok out ∧
      AcceptingTrace draw64 (2^64) n.val s.val word out.2.val ∧
      out.1.val = word * n.val / 2^64 ∧ out.1.val < n.val := by
  obtain ⟨word, finalState, trace⟩ := gen_mod_u64_has_trace s.val n.val s.bv.isLt hn n.bv.isLt
  obtain ⟨out, hrun, hword, hbound, hstate⟩ := gen_mod_u64_trace s n hn trace
  exact ⟨out, word, hrun, hstate.symm ▸ trace, hword, hbound⟩

end Fastrand
