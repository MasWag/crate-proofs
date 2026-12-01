import Proofs.StepComposition
import Specs.Partition

open Aeneas Aeneas.Std utf8_iter
namespace Utf8Iter

def asByte (a : U8) : UInt8 := UInt8.ofNat a.val

@[simp] theorem asByte_toNat (a : U8) : (asByte a).toNat = a.val := by
  have h : a.val < 256 := by scalar_tac
  simp [asByte, Nat.mod_eq_of_lt h]

def validTwo (a b : U8) : Prop :=
  194 ≤ a.val ∧ a.val ≤ 223 ∧ 128 ≤ b.val ∧ b.val ≤ 191

def prefixTwo (a b : U8) : Prop :=
  194 ≤ a.val ∧ a.val ≤ 244 ∧ Spec.allowedSecond a.val b.val

def validThree (a b d : U8) : Prop :=
  224 ≤ a.val ∧ a.val ≤ 239 ∧ prefixTwo a b ∧ 128 ≤ d.val ∧ d.val ≤ 191

def prefixFour (a b d : U8) : Prop :=
  240 ≤ a.val ∧ a.val ≤ 244 ∧ prefixTwo a b ∧ 128 ≤ d.val ∧ d.val ≤ 191

def validFour (a b d e : U8) : Prop :=
  prefixFour a b d ∧ 128 ≤ e.val ∧ e.val ≤ 191


instance (a b : U8) : Decidable (validTwo a b) := by unfold validTwo; infer_instance
instance (a b : U8) : Decidable (prefixTwo a b) := by unfold prefixTwo; infer_instance
instance (a b d : U8) : Decidable (validThree a b d) := by unfold validThree; infer_instance
instance (a b d : U8) : Decidable (prefixFour a b d) := by unfold prefixFour; infer_instance
instance (a b d e : U8) : Decidable (validFour a b d e) := by unfold validFour; infer_instance
abbrev validAscii (a : U8) : Prop := a.val ≤ 127

def standardChecks : StepChecks where
  ascii a := decide (validAscii a)
  two a b := decide (validTwo a b)
  three a b d := decide (validThree a b d)
  four a b d e := decide (validFour a b d e)
  prefix2 a b := decide (prefixTwo a b)
  prefix3 a b d := decide (prefixFour a b d)

private theorem allowedSecond_two {a b : Nat} (ha₁ : 194 ≤ a) (ha₂ : a ≤ 223) :
    Spec.allowedSecond a b = Spec.between b 128 191 := by
  unfold Spec.allowedSecond
  split <;> first | rfl | omega

theorem allowedSecond_cont {a b : Nat} (h : Spec.allowedSecond a b = true) :
    128 ≤ b ∧ b ≤ 191 := by
  unfold Spec.allowedSecond at h
  split at h <;> simp [Spec.between] at h <;> omega

def canonicalFirst (bytes : List U8) : Nat × Option (List U8) :=
  match bytes with
  | [] => (0, none)
  | a :: rest =>
    let ans := Spec.first (asByte a) (rest.map asByte)
    (ans.1, ans.2.map (fun _ => bytes.take ans.1))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem front_plan_correct (xs : List U8) :
    forwardPlan standardChecks xs = canonicalFirst xs := by
  rcases xs with _ | ⟨a, rs⟩
  · rfl
  simp only [canonicalFirst, Spec.first, asByte_toNat, Spec.width, Spec.between]
  by_cases ha : a.val ≤ 127
  · have h₂ : ¬ 194 ≤ a.val := by omega
    have h₃ : ¬ 224 ≤ a.val := by omega
    have h₄ : ¬ 240 ≤ a.val := by omega
    rcases rs with _ | ⟨b, _ | ⟨d, _ | ⟨e, rs⟩⟩⟩ <;>
      simp [forwardPlan, utf8_iter.forwardFallbackPlan, standardChecks, validFour, prefixFour, Spec.continuations, ha, h₂, h₃, h₄]
  · simp only [ha, ite_false]
    by_cases ha₂ : 194 ≤ a.val ∧ a.val ≤ 223
    · have h₃ : ¬ 224 ≤ a.val := by omega
      have h₄ : ¬ 240 ≤ a.val := by omega
      have h₀ : 194 ≤ a.val ∧ a.val ≤ 244 := by omega
      simp only [ha₂, decide_true, ite_true]
      rcases rs with _ | ⟨b, _ | ⟨d, _ | ⟨e, rs⟩⟩⟩ <;>
        simp [forwardPlan, utf8_iter.forwardFallbackPlan, standardChecks,
          Spec.continuations, validTwo, validThree, validFour, prefixTwo, prefixFour,
          allowedSecond_two ha₂.1 ha₂.2, Spec.between, ha, ha₂, h₀, h₃, h₄] <;>
        split <;> simp_all
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ha₂, ite_false]
      have h2 (b : U8) : ¬ validTwo a b := fun h => ha₂ ⟨h.1, h.2.1⟩
      by_cases ha₃ : 224 ≤ a.val ∧ a.val ≤ 239
      · simp only [ha₃, ite_true]
        have h₄ : ¬ 240 ≤ a.val := by omega
        have h₀ : 194 ≤ a.val ∧ a.val ≤ 244 := by omega
        rcases rs with _ | ⟨b, _ | ⟨d, _ | ⟨e, rs⟩⟩⟩ <;>
          simp [forwardPlan, forwardFallbackPlan, standardChecks, Spec.continuations,
            validThree, validFour, prefixTwo, prefixFour, Spec.between, ha, h2, ha₃, h₀, h₄] <;>
          (repeat' split) <;> simp_all
      · simp only [ha₃, ite_false]
        have h3 (b d : U8) : ¬ validThree a b d := fun h => ha₃ ⟨h.1, h.2.1⟩
        by_cases ha₄ : 240 ≤ a.val ∧ a.val ≤ 244
        · simp only [ha₄, ite_true]
          have h₀ : 194 ≤ a.val ∧ a.val ≤ 244 := by omega
          rcases rs with _ | ⟨b, _ | ⟨d, _ | ⟨e, rs⟩⟩⟩ <;>
            simp [forwardPlan, forwardFallbackPlan, standardChecks, Spec.continuations,
              validFour, prefixTwo, prefixFour, Spec.between, ha, h2, h3, ha₄, h₀] <;>
            (repeat' split) <;> simp_all
        · simp only [ha₄, ite_false]
          have h₀ : ¬ (194 ≤ a.val ∧ a.val ≤ 244) := by omega
          have hp (b : U8) : ¬ prefixTwo a b := fun h => h₀ ⟨h.1, h.2.1⟩
          have hp4 (b d : U8) : ¬ prefixFour a b d := fun h => ha₄ ⟨h.1, h.2.1⟩
          rcases rs with _ | ⟨b, _ | ⟨d, _ | ⟨e, rs⟩⟩⟩ <;>
            simp [forwardPlan, forwardFallbackPlan, standardChecks, validFour, ha, h2, h3, hp, hp4]


def mapShape (decision : Nat × Option (List U8)) : Nat × Option (List UInt8) :=
  (decision.1, decision.2.map (List.map asByte))

private def singlePlan (a : U8) (rest : List U8) : Option (Nat × Option (List U8)) :=
  let decision := forwardPlan standardChecks (a :: rest)
  if decision.1 = rest.length + 1 then some decision else none

private theorem single_plan_correct (a : U8) (rest : List U8) :
    (singlePlan a rest).map mapShape =
      Spec.singleShape (asByte a) (rest.map asByte) := by
  simp only [singlePlan, front_plan_correct, canonicalFirst, Spec.singleShape, List.length_map]
  rcases ans : Spec.first (asByte a) (rest.map asByte) with ⟨n, cp⟩
  dsimp only
  split
  · rename_i he
    simp [mapShape, he, List.take_length, Nat.add_comm, Function.comp_def]
  · rfl

private theorem validTwo_prefixTwo {a b : U8} (h : validTwo a b) : prefixTwo a b := by
  have hlo := h.1
  have hhi := h.2.1
  exact ⟨hlo, by omega, by simpa [allowedSecond_two hlo hhi, Spec.between] using h.2.2⟩

private theorem single_one (a : U8) :
    singlePlan a [] = some (if standardChecks.ascii a then (1, some [a]) else (1, none)) := by
  simp only [singlePlan, forwardPlan, forwardFallbackPlan]
  split <;> simp_all

private theorem single_two (a b : U8) :
    singlePlan a [b] =
      if standardChecks.two a b then some (2, some [a, b])
      else if standardChecks.prefix2 a b then some (2, none) else none := by
  simp only [singlePlan, forwardPlan, forwardFallbackPlan, standardChecks, decide_eq_true_eq,
    List.length_cons, List.length_nil]
  by_cases ha : a.val ≤ 127
  · have h2 : ¬ validTwo a b := fun h => by have := h.1; omega
    have hp : ¬ prefixTwo a b := fun h => by have := h.1; omega
    simp [ha, h2, hp]
  · simp only [ha, ite_false]
    (repeat' split) <;> simp_all

private theorem single_three (a b d : U8) :
    singlePlan a [b, d] =
      if standardChecks.three a b d then some (3, some [a, b, d])
      else if standardChecks.prefix3 a b d then some (3, none) else none := by
  simp only [singlePlan, forwardPlan, forwardFallbackPlan, standardChecks, decide_eq_true_eq,
    List.length_cons, List.length_nil]
  by_cases ha : a.val ≤ 127
  · have h3 : ¬ validThree a b d := fun h => by have := h.1; omega
    have hp : ¬ prefixFour a b d := fun h => by have := h.1; omega
    simp [ha, h3, hp]
  · simp only [ha, ite_false]
    by_cases h2 : validTwo a b
    · have h3 : ¬ validThree a b d := fun h => by have := h.1; have := h2.2.1; omega
      have hp : ¬ prefixFour a b d := fun h => by have := h.1; have := h2.2.1; omega
      simp [h2, h3, hp]
    · simp only [h2, ite_false]
      (repeat' split) <;> simp_all

private theorem single_four (a b d e : U8) :
    singlePlan a [b, d, e] =
      if standardChecks.four a b d e then some (4, some [a, b, d, e]) else none := by
  simp only [singlePlan, forwardPlan, forwardFallbackPlan, standardChecks, decide_eq_true_eq,
    List.length_cons, List.length_nil]
  (repeat' split) <;> simp_all

private theorem trailing_two (a b : U8) (h : prefixTwo b a) :
    standardChecks.ascii a = false := by
  have := (allowedSecond_cont h.2.2).1
  simp [standardChecks, show ¬ a.val ≤ 127 by omega]

private theorem trailing_three (a b d : U8) (h : validThree d b a ∨ prefixFour d b a) :
    standardChecks.ascii a = false ∧ standardChecks.two b a = false ∧
      standardChecks.prefix2 b a = false := by
  have hpre : prefixTwo d b := h.elim (fun h => h.2.2.1) (fun h => h.2.2.1)
  have ha : 128 ≤ a.val := h.elim (fun h => h.2.2.2.1) (fun h => h.2.2.2.1)
  have hb := (allowedSecond_cont hpre.2.2).2
  have h2 : ¬ validTwo b a := fun h => by have := h.1; omega
  have hp : ¬ prefixTwo b a := fun h => by have := h.1; omega
  simp [standardChecks, h2, hp, show ¬ a.val ≤ 127 by omega]

private def suffixPlan : List U8 → Nat × Option (List U8)
  | [] => (0, none)
  | a :: rest =>
    let one := singlePlan a []
    let two := rest.head?.bind (fun b => singlePlan b [a])
    let three := (rest.drop 1).head?.bind (fun d => singlePlan d (rest.take 1 ++ [a]))
    let four := (rest.drop 2).head?.bind (fun e => singlePlan e ((rest.take 2).reverse ++ [a]))
    (four.or (three.or (two.or one))).getD (0, none)

private theorem mapShape_getD (x : Option (Nat × Option (List U8)))
    (d : Nat × Option (List U8)) :
    mapShape (x.getD d) = (x.map mapShape).getD (mapShape d) := by
  cases x <;> rfl

private theorem mapShape_empty : mapShape (0, none) = (0, none) := rfl

private theorem suffix_plan_correct (xs : List U8) :
    mapShape (suffixPlan xs) = Spec.lastShapeRev (xs.map asByte) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, xs⟩⟩⟩⟩ <;>
    simp [suffixPlan, Spec.lastShapeRev, mapShape_getD, single_plan_correct, mapShape_empty]

private theorem fallback_suffix_cons_one (a : U8) :
    backwardFallbackPlan standardChecks [a] = (singlePlan a []).getD (0, none) := by
  simp only [backwardFallbackPlan, single_one]
  split <;> rfl

private theorem fallback_suffix_cons_two (a b : U8) :
    backwardFallbackPlan standardChecks [a, b] =
      (singlePlan b [a]).getD ((singlePlan a []).getD (0, none)) := by
  simp only [backwardFallbackPlan, single_two, single_one, standardChecks, decide_eq_true_eq]
  by_cases h2 : validTwo b a
  · have ha := trailing_two a b (validTwo_prefixTwo h2)
    simp [standardChecks, decide_eq_false_iff_not] at ha
    simp [ha, h2]
  · by_cases hp : prefixTwo b a
    · have ha := trailing_two a b hp
      simp [standardChecks, decide_eq_false_iff_not] at ha
      simp [ha, h2, hp]
    · simp only [h2, hp, ite_false]
      split <;> rfl

private theorem fallback_suffix_cons_three (a b d : U8) (xs : List U8) :
    backwardFallbackPlan standardChecks (a :: b :: d :: xs) =
      (singlePlan d [b, a]).getD
        ((singlePlan b [a]).getD ((singlePlan a []).getD (0, none))) := by
  simp only [backwardFallbackPlan, single_three]
  by_cases h3 : validThree d b a
  · obtain ⟨ha, h2, hp2⟩ := trailing_three a b d (.inl h3)
    have ht : standardChecks.three d b a = true := by simp [standardChecks, h3]
    simp [ha, h2, ht]
  · by_cases hp3 : prefixFour d b a
    · obtain ⟨ha, h2, hp2⟩ := trailing_three a b d (.inr hp3)
      have ht : standardChecks.three d b a = false := by simp [standardChecks, h3]
      have hp : standardChecks.prefix3 d b a = true := by simp [standardChecks, hp3]
      simp [ha, h2, ht, hp]
    · have hf3 : standardChecks.three d b a = false := by simp [standardChecks, h3]
      have hfp3 : standardChecks.prefix3 d b a = false := by simp [standardChecks, hp3]
      simp only [hf3, hfp3, Bool.false_eq_true, ite_false, Option.getD_none]
      simpa only [backwardFallbackPlan] using fallback_suffix_cons_two a b

private theorem backward_plan_eq_suffix (xs : List U8) :
    backwardPlan standardChecks xs = suffixPlan xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, xs⟩⟩⟩⟩
  · rfl
  · simpa [backwardPlan, suffixPlan] using fallback_suffix_cons_one a
  · simpa [backwardPlan, suffixPlan] using fallback_suffix_cons_two a b
  · simpa [backwardPlan, suffixPlan] using fallback_suffix_cons_three a b d []
  · simp only [backwardPlan, suffixPlan, List.head?_cons, Option.bind_some, List.drop_succ_cons,
      List.drop_zero, List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, single_four]
    split
    · rfl
    · simpa using fallback_suffix_cons_three a b d (e :: xs)

theorem back_plan_correct (xs : List U8) :
    mapShape (backwardPlan standardChecks xs) = Spec.lastShapeRev (xs.map asByte) := by
  rw [backward_plan_eq_suffix, suffix_plan_correct]

end Utf8Iter
