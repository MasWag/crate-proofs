import Proofs.GenModProof

open Aeneas Aeneas.Std Result

namespace Fastrand

private theorem accepts_first_of_dvd {draw : Nat → Nat × Nat} {base bound seed : Nat}
    (divisor : bound ∣ base) :
    AcceptingTrace draw base bound seed (draw seed).1 (draw seed).2 := by
  apply AcceptingTail.accept
  rw [Nat.mod_eq_zero_of_dvd divisor]
  exact Nat.zero_le _

/-- A divisor bound accepts the first 32-bit draw and consumes one Weyl increment. -/
theorem gen_mod_u32_divisor (state : U64) (n : U32) (divisor : n.val ∣ 2^32) :
    ∃ out, fastrand.Rng.gen_mod_u32 state n = ok out ∧
      out.1.val = Spec.word32 state.val * n.val / 2^32 ∧ out.1.val < n.val ∧
      out.2.val = Spec.advance state.val :=
  gen_mod_u32_trace state n (Nat.pos_of_dvd_of_pos divisor (by decide))
    (accepts_first_of_dvd divisor)

/-- A divisor bound accepts the first 64-bit draw and consumes one Weyl increment. -/
theorem gen_mod_u64_divisor (state : U64) (n : U64) (divisor : n.val ∣ 2^64) :
    ∃ out, fastrand.Rng.gen_mod_u64 state n = ok out ∧
      out.1.val = Spec.word state.val * n.val / 2^64 ∧ out.1.val < n.val ∧
      out.2.val = Spec.advance state.val :=
  gen_mod_u64_trace state n (Nat.pos_of_dvd_of_pos divisor (by decide))
    (accepts_first_of_dvd divisor)

/-- A divisor bound accepts the first 128-bit draw and consumes two Weyl increments. -/
theorem gen_mod_u128_divisor (state : U64) (n : U128) (divisor : n.val ∣ 2^128) :
    ∃ out, fastrand.Rng.gen_mod_u128 state n = ok out ∧
      out.1.val = Spec.word128 state.val * n.val / 2^128 ∧ out.1.val < n.val ∧
      out.2.val = Spec.advance (Spec.advance state.val) :=
  gen_mod_u128_trace state n (Nat.pos_of_dvd_of_pos divisor (by decide))
    (accepts_first_of_dvd divisor)

end Fastrand
