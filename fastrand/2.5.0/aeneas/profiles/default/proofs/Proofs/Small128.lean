import Proofs.Termination

open Aeneas Aeneas.Std Result

namespace Fastrand

open Spec

local notation "B" => (2^64 : Nat)

private def pairOrbit (seed count : Nat) : Nat := stateAt seed (2 * count)

private theorem pairOrbit_step (seed count : Nat) :
    (draw128 (pairOrbit seed count)).2 = pairOrbit seed (count + 1) := by
  change advance (advance (stateAt seed (2 * count))) = stateAt seed (2 * (count + 1))
  rw [orbit_step, orbit_step]
  congr 1

/-- A 128-bit draw advances twice, so the orbit visits every state of the initial parity. -/
private theorem pairOrbit_reaches (seed target : Nat) (seedBound : seed < B)
    (targetBound : target < B) (parity : seed % 2 = target % 2) :
    ∃ count, pairOrbit seed count = target := by
  let delta := B + target - seed
  let inverse := 0x32e25c49d2beaf2d
  let increment := 0x2d358dccaa6c78a5
  have inverseEq : Nat.ModEq B (inverse * increment) 1 := by decide
  have sumEq : seed + delta = B + target := by dsimp only [delta]; omega
  have evenDelta : 2 * (delta / 2) = delta := by omega
  let count := delta / 2 * inverse
  have mulEq : 2 * count * increment = delta * (inverse * increment) := calc
    _ = (2 * (delta / 2)) * (inverse * increment) := by simp only [count, Nat.mul_assoc]
    _ = _ := by rw [evenDelta]
  refine ⟨count, ?_⟩
  calc
    pairOrbit seed count = (seed + delta * (inverse * increment)) % B := by
      unfold pairOrbit stateAt
      rw [mulEq]
    _ = (seed + delta * 1) % B := (inverseEq.mul_left delta).add_left seed
    _ = target := by rw [Nat.mul_one, sumEq, Nat.add_mod_left, Nat.mod_eq_of_lt targetBound]

/-- A reachable accepting draw supplies the finite trace for the original sampler. -/
theorem gen_mod_u128_from_target (seed : U64) (n : U128) (positive : 0 < n.val)
    (eventual : ∃ target, target < B ∧ seed.val % 2 = target % 2 ∧
      2^128 % n.val ≤ (draw128 target).1 * n.val % 2^128) :
    ∃ out word, fastrand.Rng.gen_mod_u128 seed n = ok out ∧
      AcceptingTrace draw128 (2^128) n.val seed.val word out.2.val ∧
      out.1.val = word * n.val / 2^128 ∧ out.1.val < n.val := by
  obtain ⟨target, targetBound, parity, accepted⟩ := eventual
  obtain ⟨count, reached⟩ := pairOrbit_reaches seed.val target seed.hBounds targetBound parity
  have init : pairOrbit seed.val 0 = seed.val := by
    simpa only [pairOrbit, stateAt, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] using
      Nat.mod_eq_of_lt (show seed.val < B from seed.hBounds)
  have acceptedAt : 2^128 % n.val ≤ (draw128 (pairOrbit seed.val (0 + count))).1 * n.val % 2^128 := by
    simpa only [Nat.zero_add, reached] using accepted
  obtain ⟨word, finalState, trace⟩ := accepting_trace_from_index draw128
    (2^128) n.val (pairOrbit seed.val) (pairOrbit_step seed.val) count 0 acceptedAt
  rw [init] at trace
  obtain ⟨out, run, value, range, state⟩ := gen_mod_u128_trace seed n positive trace
  exact ⟨out, word, run, state.symm ▸ trace, value, range⟩

private theorem accepts_of_positive_small_product (word bound : Nat)
    (wordPos : 0 < word) (boundPos : 0 < bound) (productFits : word * bound < 2^128) :
    2^128 % bound ≤ word * bound % 2^128 := by
  rw [Nat.mod_eq_of_lt productFits]
  exact (Nat.le_of_lt (Nat.mod_lt _ boundPos)).trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right bound wordPos)

/-- For every seed, a positive bound up to 30610519421262447233 has a first
accepted draw. The two witness seeds give positive 128-bit words with zero
high halves, one in each parity class. -/
theorem gen_mod_u128_small_total (seed : U64) (n : U128) (positive : 0 < n.val)
    (small : n.val ≤ 30610519421262447233) :
    ∃ out word, fastrand.Rng.gen_mod_u128 seed n = ok out ∧
      AcceptingTrace draw128 (2^128) n.val seed.val word out.2.val ∧
      out.1.val = word * n.val / 2^128 ∧ out.1.val < n.val := by
  apply gen_mod_u128_from_target seed n positive
  by_cases even : seed.val % 2 = 0
  · refine ⟨0x5e82bdc6ebc23424, by decide, even, ?_⟩
    have witness : (draw128 0x5e82bdc6ebc23424).1 = 2070179930518308541 := by decide
    rw [witness]
    exact accepts_of_positive_small_product _ _ (by decide) positive
      ((Nat.mul_le_mul_left _ small).trans_lt (by decide))
  · have odd : seed.val % 2 = 1 := by omega
    refine ⟨0xd2ca72335593875b, by decide, odd, ?_⟩
    have witness : (draw128 0xd2ca72335593875b).1 = 11116517241604665558 := by decide
    rw [witness]
    exact accepts_of_positive_small_product _ _ (by decide) positive
      ((Nat.mul_le_mul_left _ small).trans_lt (by decide))

private theorem accepts_scaled_bound (word scale : Nat)
    (accepted : B % scale ≤ (word % B) * scale % B) :
    2^128 % (B * scale) ≤ word * (B * scale) % 2^128 := by
  change (B * B) % (B * scale) ≤ word * (B * scale) % (B * B)
  rw [Nat.mul_left_comm word B scale, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  rw [Nat.mod_mul_mod] at accepted
  exact Nat.mul_le_mul_left B accepted

private theorem consecutive_low_targets (seed : Nat) :
    (∃ target, target < B ∧ seed % 2 = target % 2 ∧
      (draw128 target).1 % B = 7564430103162786492) ∧
    (∃ target, target < B ∧ seed % 2 = target % 2 ∧
      (draw128 target).1 % B = 7564430103162786492 + 1) := by
  by_cases even : seed % 2 = 0
  · exact ⟨⟨0x139744e26826c4c8, by decide, even, by decide⟩,
      ⟨0x8e3da617b816d8d0, by decide, even, by decide⟩⟩
  · have odd : seed % 2 = 1 := by omega
    exact ⟨⟨0x8b4f104ed5f82991, by decide, odd, by decide⟩,
      ⟨0x08a56e8945e87589, by decide, odd, by decide⟩⟩

/-- For every positive multiple of 2^64, each parity class contains two draws
with consecutive low halves. The low halves determine acceptance at this bound. -/
theorem gen_mod_u128_scaled_total (seed : U64) (n : U128) (positive : 0 < n.val)
    (multiple : B ∣ n.val) :
    ∃ out word, fastrand.Rng.gen_mod_u128 seed n = ok out ∧
      AcceptingTrace draw128 (2^128) n.val seed.val word out.2.val ∧
      out.1.val = word * n.val / 2^128 ∧ out.1.val < n.val := by
  obtain ⟨scale, scaled⟩ := multiple
  have scalePos : 0 < scale := by
    have : 0 < B * scale := scaled ▸ positive
    exact Nat.pos_of_mul_pos_left this
  have scaleBound : scale < B := by
    have bound : B * scale < B * B := scaled ▸ n.hBounds
    exact Nat.lt_of_mul_lt_mul_left bound
  apply gen_mod_u128_from_target seed n positive
  obtain ⟨first, second⟩ := consecutive_low_targets seed.val
  rcases consecutive_has_accepted B scale 7564430103162786492 scalePos scaleBound with ha | ha
  · obtain ⟨target, bound, parity, low⟩ := first
    refine ⟨target, bound, parity, ?_⟩
    rw [scaled]
    apply accepts_scaled_bound
    rwa [low]
  · obtain ⟨target, bound, parity, low⟩ := second
    refine ⟨target, bound, parity, ?_⟩
    rw [scaled]
    apply accepts_scaled_bound
    rwa [low]

end Fastrand
