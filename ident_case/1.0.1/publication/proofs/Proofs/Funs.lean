import Proofs.Loops
import Proofs.Model

/-!
# Specifications of the adapted case-conversion helpers (proof implementation)
-/

open Aeneas Aeneas.Std Aeneas.Std.WP
open IdentCaseSpec

namespace IdentCaseProofs

theorem bytes_getElem? (s : Slice U8) (i : Nat) :
    (bytes s)[i]? = (s.val[i]?).map (fun b => b.val) := by
  simp [bytes]

theorem is_char_boundary_spec (s : Slice U8) (i : Usize) :
    ident_case.adapted.is_char_boundary s i = .ok (isCharBoundary (bytes s) i.val) := by
  unfold ident_case.adapted.is_char_boundary isCharBoundary
  by_cases h0 : i.val = 0
  · have : i = 0#usize := by scalar_tac
    simp [this]
  · have h0' : ¬ i = 0#usize := by intro h; apply h0; simp [h]
    simp only [h0', ite_false, h0]
    by_cases hl : i.val < s.length
    · have hl' : i < s.len := by scalar_tac
      simp only [hl', ite_true]
      have hidx := ok_of_spec (Slice.index_usize_spec s i hl)
      obtain ⟨x, hx, hxv⟩ := hidx
      rw [hx, bind_ok, is_char_start_spec, startB_eq]
      rw [bytes_getElem?, List.getElem?_eq_getElem hl]
      simp [hxv]
    · have hl' : ¬ i < s.len := by scalar_tac
      simp only [hl', ite_false]
      rw [bytes_getElem?, List.getElem?_eq_none (by simp only [Slice.length] at hl; omega)]
      simp only [Option.map_none]
      congr 1
      have hiff : (i = s.len) ↔ (i.val = s.length) := by
        constructor <;> intro h <;> scalar_tac
      by_cases he : i.val = s.length
      · simp [hiff.mpr he, he]
      · have : ¬ i = s.len := fun h => he (hiff.mp h)
        simp [this, he]

/-! ## `lower_first`: `s[..1].to_ascii_lowercase() + &s[1..]` -/

theorem lower_first_loop_spec (s : Slice U8) (v : alloc.vec.Vec U8) (i : Usize) (p : List Nat)
    (hp : p.length = 1) (h1 : 1 ≤ i.val) (hi : i.val ≤ s.length)
    (hv : vbytes v = p ++ ((bytes s).take i.val).drop 1) :
    ident_case.adapted.lower_first_loop s v i ⦃ w => vbytes w = p ++ (bytes s).drop 1 ⦄ := by
  unfold ident_case.adapted.lower_first_loop
  apply loop.spec_decr_nat (fun q : alloc.vec.Vec U8 × Usize => s.length - q.2.val)
    (fun q => 1 ≤ q.2.val ∧ q.2.val ≤ s.length ∧ vbytes q.1 = p ++ ((bytes s).take q.2.val).drop 1)
  · rintro ⟨w, j⟩ ⟨hj1, hj, hw⟩
    simp only at hj1 hj hw
    simp only [ident_case.adapted.lower_first_loop.body]
    split
    next hlt =>
      have hjl : j.val < s.length := by scalar_tac
      have hwl : w.length < Usize.max := by
        have h := congrArg List.length hw
        simp only [vbytes_length, List.length_append, hp, List.length_drop, List.length_take,
          bytes_length, Nat.min_eq_left hj] at h
        have := slice_len_le s; omega
      step as ⟨x, hx⟩
      apply spec_bind (push_spec w x hwl); rintro w1 ⟨hw1, -⟩
      have hlen1 : 1 ≤ ((bytes s).take j.val).length := by
        simp only [List.length_take, bytes_length, Nat.min_eq_left hj]; exact hj1
      step as ⟨j1, hj1'⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hw1, hw, hj1', bytes_take_succ s j.val hjl, hx, List.drop_append_of_le_length hlen1]
      simp
    next hge =>
      apply (spec_ok _).mpr
      have : j.val = s.length := by scalar_tac
      dsimp only
      rw [hw, this, ← bytes_length, List.take_length]
  · exact ⟨h1, hi, hv⟩

theorem lower_first_ok (s : Slice U8) (h : charBoundary1 (bytes s) = true) :
    ident_case.adapted.lower_first s ⦃ w => vbytes w = lowerHead (bytes s) ⦄ := by
  have hne : 1 ≤ s.length := by
    cases hs : s.val with
    | nil =>
      simp [charBoundary1, isCharBoundary, bytes, hs] at h
    | cons _ _ => simp [Slice.length, hs]
  unfold ident_case.adapted.lower_first
  rw [show (1#usize : Usize) = 1#usize from rfl, is_char_boundary_spec]
  simp only [show (1#usize : Usize).val = 1 by simp, bind_ok]
  rw [show isCharBoundary (bytes s) 1 = true from h]
  simp only [massert, ite_true, bind_ok]
  have hidx := ok_of_spec (Slice.index_usize_spec s 0#usize (by simp only [Slice.length] at hne; simp; omega))
  obtain ⟨x, hx, hxv⟩ := hidx
  rw [hx, bind_ok]
  obtain ⟨y, hy, hyv⟩ := ascii_lower_spec x
  rw [hy, bind_ok]
  apply spec_bind (push_spec _ y (by simp; scalar_tac)); rintro w1 ⟨hw1, -⟩
  have hb : bytes s = x.val :: (bytes s).drop 1 := by
    cases hs : s.val with
    | nil => simp [Slice.length, hs] at hne
    | cons a t => simp [bytes, hs] at hxv ⊢; simp [hxv]
  apply spec_mono (lower_first_loop_spec s w1 1#usize [lowerB x.val] rfl (by simp) (by simp; omega)
    (by rw [hw1, hyv]; simp))
  intro w hw
  rw [hw, hb, lowerB_eq]; simp

theorem lower_first_fail (s : Slice U8) (h : charBoundary1 (bytes s) = false) :
    ident_case.adapted.lower_first s = .fail .assertionFailure := by
  unfold ident_case.adapted.lower_first
  rw [is_char_boundary_spec]
  simp only [show (1#usize : Usize).val = 1 by simp, bind_ok]
  rw [show isCharBoundary (bytes s) 1 = false from h]
  simp [massert]

/-! ## `snake_variant` -/

/-- The classifier instance answers the pure classifier `U` on the bytes of `s` at every
offset the release consults: a non-initial offset holding a byte that starts a character.
This is the local form of the specification's `ClassifierModels` premise (which quantifies
over all slices and offsets); it is implied by the global form, so theorems using it are
at least as strong. -/
def ClassifierModels {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C)
    (U : List Nat → Nat → Bool) (s : Slice U8) : Prop :=
  ∀ (i : Usize) (b : Nat), 0 < i.val → (bytes s)[i.val]? = some b → isCont b = false →
    inst.is_uppercase_at c s i = .ok (U (bytes s) i.val)

/-- The specification's global premise implies the local one. -/
theorem classifierModels_of_global {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C)
    (U : List Nat → Nat → Bool)
    (h : ∀ (s : Slice U8) (i : Usize), inst.is_uppercase_at c s i = .ok (U (bytes s) i.val))
    (s : Slice U8) : ClassifierModels inst c U s :=
  fun i _ _ _ _ => h s i

theorem snake_variant_spec {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C)
    (U : List Nat → Nat → Bool) (s : Slice U8) (hU : ClassifierModels inst c U s)
    (hlen : 2 * s.length ≤ Usize.max) :
    ident_case.adapted.snake_variant inst c s ⦃ w => vbytes w = snakeBytes U (bytes s) ⦄ := by
  unfold ident_case.adapted.snake_variant ident_case.adapted.snake_variant_loop
  apply loop.spec_decr_nat (fun q : alloc.vec.Vec U8 × Usize => s.length - q.2.val)
    (fun q => q.2.val ≤ s.length ∧ vbytes q.1 = snakeUpto U (bytes s) q.2.val)
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    simp only [ident_case.adapted.snake_variant_loop.body]
    split
    next hlt =>
      have hjl : j.val < s.length := by scalar_tac
      have hjb : j.val < (bytes s).length := by simpa using hjl
      have hwlen : w.length ≤ 2 * j.val := by
        rw [← vbytes_length, hw]; exact snakeUpto_length U _ _ (by simpa using hj)
      step as ⟨x, hx⟩
      have hbx : (bytes s)[j.val] = x.val := by simp [bytes, hx]
      have hsucc := snakeUpto_succ U (bytes s) j.val hjb
      refine spec_bind (Pₘ := fun w1 => vbytes w1 = vbytes w ++
          (if snakeSep U (bytes s) j.val x.val then [underscore] else []) ∧
          w1.length ≤ w.length + 1) ?_ ?_
      · by_cases hj0 : j > 0#usize
        · simp only [hj0, ite_true]
          rw [is_char_start_spec, bind_ok]
          by_cases hst : startB x.val = true
          · simp only [hst, ite_true]
            rw [hU j x.val (by scalar_tac) (by rw [List.getElem?_eq_getElem hjb, hbx])
              (by rw [startB_eq] at hst; simpa using hst), bind_ok]
            by_cases hu : U (bytes s) j.val = true
            · simp only [hu, ite_true]
              apply spec_mono (push_spec w 95#u8 (by omega)); rintro w1 ⟨hw1, hw1l⟩
              have : snakeSep U (bytes s) j.val x.val = true := by
                rw [startB_eq] at hst
                simp only [snakeSep, hst, hu, Bool.and_true, decide_eq_true_eq]; scalar_tac
              simp [hw1, hw1l, this, underscore]
            · simp only [hu, Bool.false_eq_true, ite_false]
              apply (spec_ok _).mpr
              have : snakeSep U (bytes s) j.val x.val = false := by simp [snakeSep, hu]
              simp [this]
          · simp only [hst, Bool.false_eq_true, ite_false]
            apply (spec_ok _).mpr
            have : snakeSep U (bytes s) j.val x.val = false := by
              rw [startB_eq] at hst; simp at hst; simp [snakeSep, hst]
            simp [this]
        · simp only [hj0, ite_false]
          apply (spec_ok _).mpr
          have : snakeSep U (bytes s) j.val x.val = false := by
            have : j.val = 0 := by scalar_tac
            simp [snakeSep, this]
          simp [this]
      · rintro w1 ⟨hw1, hw1l⟩
        obtain ⟨y, hy, hyv⟩ := ascii_lower_spec x
        rw [hy, bind_ok]
        apply spec_bind (push_spec w1 y (by omega)); rintro w2 ⟨hw2, -⟩
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hw2, hw1, hw, hj1, hsucc, hbx, hyv, lowerB_eq]
        simp [snakeOut]
    next hge =>
      apply (spec_ok _).mpr
      have : j.val = s.length := by scalar_tac
      dsimp only
      rw [hw, this, ← bytes_length, snakeUpto_full]
  · exact ⟨by simp, by simp [snakeUpto_zero]⟩

/-! ## `pascal_field` -/

theorem pascal_field_spec (s : Slice U8) :
    ident_case.adapted.pascal_field s ⦃ w => vbytes w = pascalField (bytes s) ⦄ := by
  unfold ident_case.adapted.pascal_field ident_case.adapted.pascal_field_loop
  apply loop.spec_decr_nat (fun q : alloc.vec.Vec U8 × Bool × Usize => s.length - q.2.2.val)
    (fun q => q.2.2.val ≤ s.length ∧
      (vbytes q.1, q.2.1) = ((bytes s).take q.2.2.val).foldl pstep ([], true))
  · rintro ⟨w, b, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    simp only [ident_case.adapted.pascal_field_loop.body]
    split
    next hlt =>
      have hjl : j.val < s.length := by scalar_tac
      have hwlen : w.length ≤ j.val := by
        have h := congrArg (fun q => q.1.length) hw
        simp only [vbytes_length] at h
        have := pfold_length ((bytes s).take j.val) [] true
        simp at this; rw [h]; omega
      have hwl : w.length < Usize.max := by have := slice_len_le s; omega
      step as ⟨x, hx⟩
      have hstep : ((bytes s).take (j.val + 1)).foldl pstep ([], true) =
          pstep (((bytes s).take j.val).foldl pstep ([], true)) x.val := by
        rw [bytes_take_succ s j.val hjl, List.foldl_append, hx]; simp
      rw [← hw] at hstep
      have hx95' : (x = 95#u8) ↔ x.val = 95 := by constructor <;> intro h <;> scalar_tac
      refine spec_bind (Pₘ := fun q : alloc.vec.Vec U8 × Bool =>
          (vbytes q.1, q.2) = pstep (vbytes w, b) x.val ∧ q.1.length ≤ w.length + 1) ?_ ?_
      · by_cases h95 : x = 95#u8
        · simp only [h95, ite_true]
          apply (spec_ok _).mpr
          simp [pstep, hx95'.mp h95]
        · have hx95 : x.val ≠ 95 := fun h => h95 (hx95'.mpr h)
          simp only [h95, ite_false]
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            apply spec_bind (push_spec w x hwl); rintro w1 ⟨hw1, hw1l⟩
            apply (spec_ok _).mpr
            simp [pstep, hx95, hw1, hw1l]
          · simp only [ite_true]
            obtain ⟨y, hy, hyv⟩ := ascii_upper_spec x
            rw [hy, bind_ok]
            apply spec_bind (push_spec w y hwl); rintro w1 ⟨hw1, hw1l⟩
            apply (spec_ok _).mpr
            simp [pstep, hx95, hw1, hw1l, hyv, upperB_eq]
      · rintro ⟨w1, b1⟩ ⟨hq, -⟩
        step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hj1, hstep, ← hq]
    next hge =>
      apply (spec_ok _).mpr
      have : j.val = s.length := by scalar_tac
      dsimp only
      have h1 := congrArg Prod.fst hw
      simp only at h1
      rw [h1, this, ← bytes_length, List.take_length, pfold_pascalField]
  · exact ⟨by simp, by simp⟩

/-! ## `bytes_eq` -/

theorem bytes_eq_spec (a b : Slice U8) :
    ident_case.adapted.bytes_eq a b = .ok (decide (bytes a = bytes b)) := by
  unfold ident_case.adapted.bytes_eq
  by_cases hl : a.length = b.length
  · have hl' : (a.len != b.len) = false := by simp; scalar_tac
    simp only [hl', Bool.false_eq_true, ite_false]
    apply Eq.symm
    -- loop over equal-length slices
    have key : ∀ (i : Usize), i.val ≤ a.length →
        (a.val.take i.val).map (·.val) = (b.val.take i.val).map (·.val) →
        ident_case.adapted.bytes_eq_loop a b i ⦃ r => r = decide (bytes a = bytes b) ⦄ := by
      intro i hi hpre
      unfold ident_case.adapted.bytes_eq_loop
      apply loop.spec_decr_nat (fun j : Usize => a.length - j.val)
        (fun j => j.val ≤ a.length ∧ (a.val.take j.val).map (·.val) = (b.val.take j.val).map (·.val))
      · rintro j ⟨hj, hjp⟩
        simp only [ident_case.adapted.bytes_eq_loop.body]
        split
        next hlt =>
          have hja : j.val < a.length := by scalar_tac
          have hjb : j.val < b.length := by rw [← hl]; exact hja
          obtain ⟨x, hx1, hx⟩ := ok_of_spec (Slice.index_usize_spec a j hja)
          obtain ⟨y, hy1, hy⟩ := ok_of_spec (Slice.index_usize_spec b j hjb)
          rw [hx1, bind_ok, hy1, bind_ok]
          by_cases hxy : x = y
          · have hne : (x != y) = false := by simp [hxy]
            simp only [hne, Bool.false_eq_true, ite_false]
            step as ⟨j1, hj1⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [hj1, List.take_succ, List.take_succ, List.getElem?_eq_getElem hja,
              List.getElem?_eq_getElem hjb]
            simp [hjp, ← hx, ← hy, hxy]
          · have hne : x != y := by simp [hxy]
            simp only [hne, ite_true]
            apply (spec_ok _).mpr
            dsimp only
            symm; simp only [decide_eq_false_iff_not]
            intro he
            have := congrArg (fun l => l[j.val]?) he
            simp [bytes, List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hjb, ← hx, ← hy] at this
            exact hxy (by scalar_tac)
        next hge =>
          apply (spec_ok _).mpr
          have : j.val = a.length := by scalar_tac
          dsimp only
          symm; simp only [decide_eq_true_eq]
          have h2 := hjp
          rw [this, List.take_of_length_le (le_of_eq rfl),
            List.take_of_length_le (le_of_eq hl.symm)] at h2
          exact h2
      · exact ⟨hi, hpre⟩
    have := ok_of_spec (key 0#usize (by simp) (by simp))
    obtain ⟨r, hr, hrv⟩ := this
    rw [hr, hrv]
  · have hl' : (a.len != b.len) = true := by simp; scalar_tac
    simp only [hl', ite_true]
    congr 1
    symm; simp only [decide_eq_false_iff_not]
    intro he; apply hl
    have := congrArg List.length he; simpa using this

end IdentCaseProofs
