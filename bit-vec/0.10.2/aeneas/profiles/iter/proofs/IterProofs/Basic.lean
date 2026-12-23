import IterSpecs

/-!
# Basic facts about `LawfulBlock` and the bit-level model

Proof-side helpers only (no contracts here).  Total block operations are named by
choice from the `LawfulBlock` premises so that they can be rewritten under
binders in the generated monadic code.
-/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

theorem spec_iff_exists {α} {m : Result α} {p : α → Prop} :
    spec m p ↔ ∃ v, m = ok v ∧ p v := by
  cases m <;> simp

theorem testBit_two_pow_sub_one_sub (w x t : Nat) (hx : x < 2 ^ w) :
    (2 ^ w - 1 - x).testBit t = (decide (t < w) && !x.testBit t) := by
  have h1 : (~~~ (BitVec.ofNat w x)).toNat = 2 ^ w - 1 - x := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [← h1, BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  by_cases ht : t < w <;> simp [ht]

theorem eq_ok_of_spec {α} {m : Result α} {x : α} (h : spec m (fun r => r = x)) : m = ok x := by
  obtain ⟨r, hr, rfl⟩ := spec_iff_exists.1 h; exact hr

theorem bind_new_debug {T : Type _} {β : Type _} (D : core.fmt.Debug T) (x : T)
    (f : core.fmt.rt.Argument → Result β) :
    Std.bind (core.fmt.rt.Argument.new_debug D x) f = f (() : Unit) := Std.bind_ok _ _

theorem bind_args_new {N M : Usize} {β : Type _} (a : Std.Array U8 N) (b : Std.Array core.fmt.rt.Argument M)
    (f : core.fmt.Arguments → Result β) :
    Std.bind (core.fmt.Arguments.new a b) f = f (() : Unit) := Std.bind_ok _ _

theorem bind_eq_ok_inv {α β} (m : Result α) (f : α → Result β) (x : β)
    (h : Std.bind m f = ok x) : ∃ a, m = ok a ∧ f a = ok x := by
  cases m with
  | ret a =>
    refine ⟨a, rfl, ?_⟩
    have : Std.bind (ok a) f = f a := bind_ok a f
    rw [← this]; exact h
  | vis e k => simp at h
  | div => simp at h

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem w_pos : 0 < L.w := by rcases L.w_cases with h|h|h|h <;> simp [h]
theorem w_le : L.w ≤ 64 := by rcases L.w_cases with h|h|h|h <;> simp [h]

/-! ## Chosen results of total operations -/

noncomputable def bitsU : Usize := Classical.choose L.bits_ok
theorem bits_eq : inst.bits = ok (bitsU L) := (Classical.choose_spec L.bits_ok).1
@[simp] theorem bitsU_val : (bitsU L).val = L.w := (Classical.choose_spec L.bits_ok).2

noncomputable def bytesU : Usize := Classical.choose L.bytes_ok
theorem bytes_eq : inst.bytes = ok (bytesU L) := (Classical.choose_spec L.bytes_ok).1
@[simp] theorem bytesU_val : (bytesU L).val = L.w / 8 := (Classical.choose_spec L.bytes_ok).2

noncomputable def zeroB : B := Classical.choose L.zero_ok
theorem zero_eq : inst.zero = ok (zeroB L) := (Classical.choose_spec L.zero_ok).1
@[simp] theorem toNat_zeroB : L.toNat (zeroB L) = 0 := (Classical.choose_spec L.zero_ok).2

noncomputable def oneB : B := Classical.choose L.one_ok
theorem one_eq : inst.one = ok (oneB L) := (Classical.choose_spec L.one_ok).1
@[simp] theorem toNat_oneB : L.toNat (oneB L) = 1 := (Classical.choose_spec L.one_ok).2

noncomputable def notB (x : B) : B := Classical.choose (L.not_ok x)
theorem not_eq (x : B) : inst.coreopsbitNotInst.not x = ok (notB L x) :=
  (Classical.choose_spec (L.not_ok x)).1
@[simp] theorem toNat_notB (x : B) : L.toNat (notB L x) = 2 ^ L.w - 1 - L.toNat x :=
  (Classical.choose_spec (L.not_ok x)).2

noncomputable def andB (x y : B) : B := Classical.choose (L.bitand_ok x y)
theorem and_eq (x y : B) : inst.coreopsbitBitAndInst.bitand x y = ok (andB L x y) :=
  (Classical.choose_spec (L.bitand_ok x y)).1
@[simp] theorem toNat_andB (x y : B) : L.toNat (andB L x y) = L.toNat x &&& L.toNat y :=
  (Classical.choose_spec (L.bitand_ok x y)).2

noncomputable def orB (x y : B) : B := Classical.choose (L.bitor_ok x y)
theorem or_eq (x y : B) : inst.coreopsbitBitOrInst.bitor x y = ok (orB L x y) :=
  (Classical.choose_spec (L.bitor_ok x y)).1
@[simp] theorem toNat_orB (x y : B) : L.toNat (orB L x y) = L.toNat x ||| L.toNat y :=
  (Classical.choose_spec (L.bitor_ok x y)).2

noncomputable def xorB (x y : B) : B := Classical.choose (L.bitxor_ok x y)
theorem xor_eq (x y : B) : inst.coreopsbitBitXorInst.bitxor x y = ok (xorB L x y) :=
  (Classical.choose_spec (L.bitxor_ok x y)).1
@[simp] theorem toNat_xorB (x y : B) : L.toNat (xorB L x y) = L.toNat x ^^^ L.toNat y :=
  (Classical.choose_spec (L.bitxor_ok x y)).2

noncomputable def orAsB (x y : B) : B := Classical.choose (L.bitor_assign_ok x y)
theorem or_assign_eq (x y : B) :
    inst.coreopsbitBitOrAssignInst.bitor_assign x y = ok (orAsB L x y) :=
  (Classical.choose_spec (L.bitor_assign_ok x y)).1
@[simp] theorem toNat_orAsB (x y : B) : L.toNat (orAsB L x y) = L.toNat x ||| L.toNat y :=
  (Classical.choose_spec (L.bitor_assign_ok x y)).2

theorem shl_spec (x : B) (n : Usize) (h : n.val < L.w) :
    inst.coreopsbitShlSelfUsizeSelfInst.shl x n ⦃ y => L.toNat y = (L.toNat x <<< n.val) % 2 ^ L.w ⦄ := by
  obtain ⟨y, hy, hv⟩ := L.shl_ok x n h
  rw [hy]; simpa using hv

theorem shr_spec (x : B) (n : Usize) (h : n.val < L.w) :
    inst.coreopsbitShrSelfUsizeSelfInst.shr x n ⦃ y => L.toNat y = L.toNat x >>> n.val ⦄ := by
  obtain ⟨y, hy, hv⟩ := L.shr_ok x n h
  rw [hy]; simpa using hv

theorem sub_spec (x y : B) (h : L.toNat y ≤ L.toNat x) :
    inst.coreopsarithSubInst.sub x y ⦃ z => L.toNat z = L.toNat x - L.toNat y ⦄ := by
  obtain ⟨z, hz, hv⟩ := L.sub_ok x y h
  rw [hz]; simpa using hv

theorem eq_eq (x y : B) :
    inst.corecmpEqInst.partialEqInst.eq x y = ok (decide (L.toNat x = L.toNat y)) := L.eq_ok x y
theorem ne_eq (x y : B) :
    inst.corecmpEqInst.partialEqInst.ne x y = ok (!decide (L.toNat x = L.toNat y)) := L.ne_ok x y

theorem toNat_lt (x : B) : L.toNat x < 2 ^ L.w := L.toNat_lt x

/-- `(1 << n) - 1` as computed by the generated code, for `n < w`. -/
theorem mask_spec (n : Usize) (h : n.val < L.w) :
    (do let t ← inst.coreopsbitShlSelfUsizeSelfInst.shl (oneB L) n
        inst.coreopsarithSubInst.sub t (oneB L)) ⦃ m => L.toNat m = 2 ^ n.val - 1 ⦄ := by
  obtain ⟨t, ht, htv⟩ := L.shl_ok (oneB L) n h
  rw [ht]
  simp only [bind_ok]
  have hpow : 2 ^ n.val < 2 ^ L.w := Nat.pow_lt_pow_right (by decide) h
  have htv' : L.toNat t = 2 ^ n.val := by
    rw [htv, toNat_oneB, Nat.one_shiftLeft, Nat.mod_eq_of_lt hpow]
  have h1 : L.toNat (oneB L) ≤ L.toNat t := by
    rw [htv', toNat_oneB]; exact Nat.one_le_two_pow
  obtain ⟨z, hz, hzv⟩ := L.sub_ok t (oneB L) h1
  rw [hz]; simp [hzv, htv']

/-! ## Bit-level facts -/

theorem testBit_notB (x : B) (t : Nat) :
    (L.toNat (notB L x)).testBit t = (decide (t < L.w) && !(L.toNat x).testBit t) := by
  rw [toNat_notB]
  exact testBit_two_pow_sub_one_sub _ _ _ (toNat_lt L x)

theorem blocks_for_bits_spec (n : Usize) :
    blocks_for_bits inst n ⦃ r => r.val = blocksFor L.w n.val ⦄ := by
  have hw := w_pos L
  unfold blocks_for_bits
  rw [bits_eq L]
  step*
  all_goals (simp only [bitsU_val, blocksFor] at *; rcases L.w_cases with h|h|h|h <;> simp only [h] at * <;> scalar_tac)

end
end bit_vec.Proofs
