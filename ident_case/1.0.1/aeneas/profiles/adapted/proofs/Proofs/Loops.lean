import Proofs.Basic

/-!
# Loop specifications for the adapted byte helpers (proof implementation)
-/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace IdentCaseProofs

theorem bytes_take_succ (s : Slice U8) (i : Nat) (h : i < s.length) :
    (bytes s).take (i + 1) = (bytes s).take i ++ [(s.val[i]'(by simpa using h)).val] := by
  simp [bytes, List.take_succ, List.getElem?_eq_getElem (by simpa using h)]

theorem slice_len_le (s : Slice U8) : s.length ≤ Usize.max := s.property

/-- Generic driver for the four byte-map loops: given the per-byte step, the loop
produces the mapped prefix. -/
theorem copy_bytes_loop_spec (s : Slice U8) (v : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ s.length) (hv : vbytes v = (bytes s).take i.val) :
    ident_case.adapted.copy_bytes_loop s v i ⦃ w => vbytes w = bytes s ⦄ := by
  unfold ident_case.adapted.copy_bytes_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U8 × Usize => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ vbytes p.1 = (bytes s).take p.2.val)
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    simp only [ident_case.adapted.copy_bytes_loop.body]
    split
    next hlt =>
      have hjl : j.val < s.length := by scalar_tac
      have hwl : w.length < Usize.max := by
        have h := congrArg List.length hw
        simp only [vbytes_length, List.length_map, List.length_take, bytes_length,
          Nat.min_eq_left hj] at h
        have := slice_len_le s; omega
      step as ⟨x, hx⟩
      apply spec_bind (push_spec w x hwl); rintro w1 ⟨hw1, -⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hw1, hw, hj1, bytes_take_succ s j.val hjl, hx]
    next hge =>
      apply (spec_ok _).mpr
      have : j.val = s.length := by scalar_tac
      dsimp only
      rw [hw, this, ← bytes_length, List.take_length]
  · exact ⟨hi, hv⟩

theorem copy_bytes_spec (s : Slice U8) :
    ident_case.adapted.copy_bytes s ⦃ w => vbytes w = bytes s ⦄ := by
  unfold ident_case.adapted.copy_bytes
  exact copy_bytes_loop_spec s _ 0#usize (by simp) (by simp)

theorem to_ascii_lowercase_spec (s : Slice U8) :
    ident_case.adapted.to_ascii_lowercase s ⦃ w => vbytes w = (bytes s).map lowerB ⦄ := by
  unfold ident_case.adapted.to_ascii_lowercase ident_case.adapted.to_ascii_lowercase_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U8 × Usize => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ vbytes p.1 = ((bytes s).take p.2.val).map lowerB)
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    simp only [ident_case.adapted.to_ascii_lowercase_loop.body]
    split
    next hlt =>
      have hjl : j.val < s.length := by scalar_tac
      have hwl : w.length < Usize.max := by
        have h := congrArg List.length hw
        simp only [vbytes_length, List.length_map, List.length_take, bytes_length,
          Nat.min_eq_left hj] at h
        have := slice_len_le s; omega
      step as ⟨x, hx⟩
      obtain ⟨y, hy, hyv⟩ := ascii_lower_spec x
      rw [hy, bind_ok]
      apply spec_bind (push_spec w y hwl); rintro w1 ⟨hw1, -⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hw1, hw, hj1, bytes_take_succ s j.val hjl, hyv, hx]; simp
    next hge =>
      apply (spec_ok _).mpr
      have : j.val = s.length := by scalar_tac
      dsimp only
      rw [hw, this, ← bytes_length, List.take_length]
  · exact ⟨by simp, by simp⟩

theorem to_ascii_uppercase_spec (s : Slice U8) :
    ident_case.adapted.to_ascii_uppercase s ⦃ w => vbytes w = (bytes s).map upperB ⦄ := by
  unfold ident_case.adapted.to_ascii_uppercase ident_case.adapted.to_ascii_uppercase_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U8 × Usize => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ vbytes p.1 = ((bytes s).take p.2.val).map upperB)
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    simp only [ident_case.adapted.to_ascii_uppercase_loop.body]
    split
    next hlt =>
      have hjl : j.val < s.length := by scalar_tac
      have hwl : w.length < Usize.max := by
        have h := congrArg List.length hw
        simp only [vbytes_length, List.length_map, List.length_take, bytes_length,
          Nat.min_eq_left hj] at h
        have := slice_len_le s; omega
      step as ⟨x, hx⟩
      obtain ⟨y, hy, hyv⟩ := ascii_upper_spec x
      rw [hy, bind_ok]
      apply spec_bind (push_spec w y hwl); rintro w1 ⟨hw1, -⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hw1, hw, hj1, bytes_take_succ s j.val hjl, hyv, hx]; simp
    next hge =>
      apply (spec_ok _).mpr
      have : j.val = s.length := by scalar_tac
      dsimp only
      rw [hw, this, ← bytes_length, List.take_length]
  · exact ⟨by simp, by simp⟩

theorem replace_underscore_spec (s : Slice U8) :
    ident_case.adapted.replace_underscore s ⦃ w => vbytes w = (bytes s).map dashB ⦄ := by
  unfold ident_case.adapted.replace_underscore ident_case.adapted.replace_underscore_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U8 × Usize => s.length - p.2.val)
    (fun p => p.2.val ≤ s.length ∧ vbytes p.1 = ((bytes s).take p.2.val).map dashB)
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    simp only [ident_case.adapted.replace_underscore_loop.body]
    split
    next hlt =>
      have hjl : j.val < s.length := by scalar_tac
      have hwl : w.length < Usize.max := by
        have h := congrArg List.length hw
        simp only [vbytes_length, List.length_map, List.length_take, bytes_length,
          Nat.min_eq_left hj] at h
        have := slice_len_le s; omega
      step as ⟨x, hx⟩
      by_cases h95 : x = 95#u8
      · simp only [h95, ite_true]
        apply spec_bind (push_spec w 45#u8 hwl); rintro w1 ⟨hw1, -⟩
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hw1, hw, hj1, bytes_take_succ s j.val hjl, ← hx, h95]; simp [dashB]
      · simp only [h95, ite_false]
        apply spec_bind (push_spec w x hwl); rintro w1 ⟨hw1, -⟩
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have hx95 : x.val ≠ 95 := by intro h; apply h95; scalar_tac
        rw [hw1, hw, hj1, bytes_take_succ s j.val hjl, ← hx]; simp [dashB, hx95]
    next hge =>
      apply (spec_ok _).mpr
      have : j.val = s.length := by scalar_tac
      dsimp only
      rw [hw, this, ← bytes_length, List.take_length]
  · exact ⟨by simp, by simp⟩

end IdentCaseProofs
