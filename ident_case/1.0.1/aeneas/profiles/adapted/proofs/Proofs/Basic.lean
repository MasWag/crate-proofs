import IdentCaseAdapted

/-!
# Basic lemmas for the adapted ident_case model (proof implementation)

Byte-list views of generated slices and vectors, total-WP-to-success bridging,
and per-helper specifications of the generated loops. Statements here are
implementation lemmas, not API contracts; the contracts are in `Proofs.Contracts`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace IdentCaseProofs

/-- The byte values of a generated slice. -/
def bytes (s : Slice U8) : List Nat := s.val.map (fun b => b.val)

/-- The byte values of a generated vector. -/
def vbytes (v : alloc.vec.Vec U8) : List Nat := v.val.map (fun b => b.val)

@[simp] theorem bytes_length (s : Slice U8) : (bytes s).length = s.length := by simp [bytes]
@[simp] theorem vbytes_length (v : alloc.vec.Vec U8) : (vbytes v).length = v.length := by
  simp [vbytes]

@[simp] theorem vbytes_deref (v : alloc.vec.Vec U8) : bytes (alloc.vec.Vec.deref v) = vbytes v := by
  simp [bytes, vbytes, alloc.vec.Vec.deref]

@[simp] theorem vbytes_new : vbytes (alloc.vec.Vec.new U8) = [] := rfl

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

theorem push_spec (v : alloc.vec.Vec U8) (x : U8) (h : v.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ w => vbytes w = vbytes v ++ [x.val] ∧ w.length = v.length + 1 ⦄ := by
  apply spec_mono (alloc.vec.Vec.push_spec v x h)
  intro w hw; simp [vbytes, hw]

/-! ## Byte functions -/

/-- ASCII lowercase of a byte value. -/
def lowerB (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b
/-- ASCII uppercase of a byte value. -/
def upperB (b : Nat) : Nat := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b
/-- Not a UTF-8 continuation byte. -/
def startB (b : Nat) : Bool := decide (b < 128 ∨ 192 ≤ b)
/-- `'_'` replaced by `'-'`. -/
def dashB (b : Nat) : Nat := if b = 95 then 45 else b

theorem ascii_lower_spec (b : U8) :
    ∃ r, ident_case.adapted.ascii_lower b = .ok r ∧ r.val = lowerB b.val := by
  unfold ident_case.adapted.ascii_lower lowerB
  by_cases h1 : 65 ≤ b.val
  · by_cases h2 : b.val ≤ 90
    · have : b ≥ 65#u8 := by scalar_tac
      have : b ≤ 90#u8 := by scalar_tac
      simp only [*, ite_true]
      have hs := ok_of_spec (U8.add_spec (x := b) (y := 32#u8) (by scalar_tac))
      obtain ⟨r, hr, hrv⟩ := hs
      refine ⟨r, hr, ?_⟩
      simp [hrv]
    · have : ¬ b ≤ 90#u8 := by scalar_tac
      have : b ≥ 65#u8 := by scalar_tac
      simp [*]
  · have : ¬ b ≥ 65#u8 := by scalar_tac
    simp [*]

theorem ascii_upper_spec (b : U8) :
    ∃ r, ident_case.adapted.ascii_upper b = .ok r ∧ r.val = upperB b.val := by
  unfold ident_case.adapted.ascii_upper upperB
  by_cases h1 : 97 ≤ b.val
  · by_cases h2 : b.val ≤ 122
    · have : b ≥ 97#u8 := by scalar_tac
      have : b ≤ 122#u8 := by scalar_tac
      simp only [*, ite_true]
      have hs := ok_of_spec (U8.sub_spec (x := b) (y := 32#u8) (by scalar_tac))
      obtain ⟨r, hr, hrv⟩ := hs
      refine ⟨r, hr, ?_⟩
      simp [hrv]
    · have : ¬ b ≤ 122#u8 := by scalar_tac
      have : b ≥ 97#u8 := by scalar_tac
      simp [*]
  · have : ¬ b ≥ 97#u8 := by scalar_tac
    simp [*]

theorem is_char_start_spec (b : U8) :
    ident_case.adapted.is_char_start b = .ok (startB b.val) := by
  unfold ident_case.adapted.is_char_start startB
  by_cases h : b.val < 128
  · have : b < 128#u8 := by scalar_tac
    simp [*]
  · have h' : ¬ b < 128#u8 := by scalar_tac
    by_cases h2 : 192 ≤ b.val
    · have : b ≥ 192#u8 := by scalar_tac
      simp [*]
    · have : ¬ b ≥ 192#u8 := by scalar_tac
      simp [*]

end IdentCaseProofs
