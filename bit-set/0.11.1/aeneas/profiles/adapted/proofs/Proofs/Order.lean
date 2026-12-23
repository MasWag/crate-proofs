import Proofs.Iter

/-!
# Equality, order and disjointness contracts C20, C34–C36 (fork C)
-/

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open BitSetModel BitSetSpecs
open bit_set

namespace BitSetProofs.It

theorem lex_eq_iff (xs ys : List Nat) : lex xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lex]
    | cons y ys =>
      simp only [lex, List.cons.injEq]
      by_cases h1 : x < y
      · simp [h1]; omega
      · by_cases h2 : y < x
        · simp [h1, h2]; omega
        · have : x = y := by omega
          simp [h1, h2, this, ih]

theorem lex_swap (xs ys : List Nat) : lex ys xs = (lex xs ys).swap := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lex, Ordering.swap]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lex, Ordering.swap]
    | cons y ys =>
      simp only [lex]
      by_cases h1 : x < y
      · have : ¬ y < x := by omega
        simp [h1, this, Ordering.swap]
      · by_cases h2 : y < x
        · simp [h1, h2, Ordering.swap]
        · simp [h1, h2, ih]

theorem lex_trans (xs ys zs : List Nat) (h1 : lex xs ys = .lt) (h2 : lex ys zs = .lt) :
    lex xs zs = .lt := by
  induction xs generalizing ys zs with
  | nil => cases zs with
    | nil => cases ys <;> simp [lex] at h1 h2
    | cons z zs => simp [lex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lex] at h1
    | cons y ys =>
      cases zs with
      | nil => simp [lex] at h2
      | cons z zs =>
        simp only [lex] at h1 h2 ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have : x < z := by omega
            simp [this]
          · by_cases hzy : z < y
            · simp [hyz, hzy] at h2
            · have : x < z := by omega
              simp [this]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at h1
          · have hxy' : x = y := by omega
            subst hxy'
            simp [hxy] at h1
            by_cases hyz : x < z
            · simp [hyz]
            · by_cases hzy : z < x
              · simp [hyz, hzy] at h2
              · simp [hyz, hzy] at h2 ⊢
                exact ih ys zs h1 h2

theorem enum_inj (S T : Finset Nat) : enum S = enum T ↔ S = T := by
  constructor
  · intro h
    have h1 := Finset.sort_toFinset S (· ≤ ·)
    have h2 := Finset.sort_toFinset T (· ≤ ·)
    unfold enum at h
    rw [← h1, ← h2, h]
  · intro h; rw [h]

theorem enum_nil (S : Finset Nat) : enum S = [] ↔ S = ∅ := by
  rw [← List.length_eq_zero_iff, enum, Finset.length_sort, Finset.card_eq_zero]

theorem usize_ne (i j : Usize) : (i != j) = !decide (i.val = j.val) := by
  by_cases h : i = j
  · subst h; simp
  · have : i.val ≠ j.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

end BitSetProofs.It

namespace BitSetProofs

theorem eq : eq_spec := by
  intro I hL a b hva hvb
  obtain ⟨x0, hx0, hrx0⟩ := iter I hL a hva
  obtain ⟨y0, hy0, hry0⟩ := iter I hL b hvb
  set R1 := enum (elems a)
  set R2 := enum (elems b)
  -- Main loop: the current states represent r1, r2 with (R1 = R2 ↔ r1 = r2).
  have main : ∀ (n : Nat) (x y : Iter) (r1 r2 : List Nat), r1.length = n → IterR x r1 → IterR y r2 →
      adapted.eq_adapted_loop I x y = ok (decide (r1 = r2)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x y r1 r2 hn hx hy
    unfold adapted.eq_adapted_loop
    rw [loop]
    obtain ⟨o, x2, h1, h2, h3⟩ := iter_next I hL x r1 hx
    simp only [adapted.eq_adapted_loop.body, h1, bind_ok]
    cases ho : o with
    | none =>
      rw [ho] at h2
      have hr1 : r1 = [] := by cases r1 <;> simp_all
      obtain ⟨o1, y2, k1, k2, k3⟩ := iter_next I hL y r2 hy
      simp only [k1, bind_ok]
      subst hr1
      cases o1 <;> cases r2 <;> simp_all [core.option.Option.is_none]
    | some i =>
      rw [ho] at h2
      obtain ⟨o1, y3, k1, k2, k3⟩ := iter_next I hL y r2 hy
      simp only [k1, bind_ok]
      cases r1 with
      | nil => simp at h2
      | cons u us =>
        simp at h2
        cases ho1 : o1 with
        | none =>
          rw [ho1] at k2
          have : r2 = [] := by cases r2 <;> simp_all
          subst this; simp
        | some i1 =>
          rw [ho1] at k2
          cases r2 with
          | nil => simp at k2
          | cons v vs =>
            simp at k2
            simp only [It.usize_ne]
            by_cases hiv : i.val = i1.val
            · have hih := ih us.length (by simp at hn; omega) x2 y3 us vs rfl h3 k3
              unfold adapted.eq_adapted_loop at hih
              simp [adapted.eq_adapted_loop.body] at hih
              simp [hiv, ← h2, ← k2]
              simpa using hih
            · simp [hiv, ← h2, ← k2]
  unfold adapted.eq_adapted
  simp only [hx0, hy0, bind_ok]
  rw [main _ x0 y0 R1 R2 rfl hrx0 hry0]
  simp [R1, R2, It.enum_inj]

theorem cmp : cmp_spec := by
  intro I hL a b hva hvb
  obtain ⟨x0, hx0, hrx0⟩ := iter I hL a hva
  obtain ⟨y0, hy0, hry0⟩ := iter I hL b hvb
  have main : ∀ (n : Nat) (x y : Iter) (r1 r2 : List Nat), r1.length = n → IterR x r1 → IterR y r2 →
      adapted.cmp_adapted_loop I x y = ok (lex r1 r2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x y r1 r2 hn hx hy
    unfold adapted.cmp_adapted_loop
    rw [loop]
    obtain ⟨o, x2, h1, h2, h3⟩ := iter_next I hL x r1 hx
    obtain ⟨o1, y3, k1, k2, k3⟩ := iter_next I hL y r2 hy
    simp only [adapted.cmp_adapted_loop.body, h1, bind_ok]
    cases ho : o with
    | none =>
      rw [ho] at h2
      have hr1 : r1 = [] := by cases r1 <;> simp_all
      subst hr1
      cases ho1 : o1 <;> rw [ho1] at k2 <;> cases r2 <;> simp_all [lex, core.option.Option.is_none]
    | some i =>
      rw [ho] at h2
      cases r1 with
      | nil => simp at h2
      | cons u us =>
        simp at h2
        cases ho1 : o1 with
        | none =>
          rw [ho1] at k2
          have : r2 = [] := by cases r2 <;> simp_all
          subst this; simp [k1, ho1, lex]
        | some i1 =>
          rw [ho1] at k2
          cases r2 with
          | nil => simp at k2
          | cons v vs =>
            simp at k2
            by_cases hlt : u < v
            · have : i.val < i1.val := by omega
              simp [k1, ho1, this, lex, hlt, h2, k2]
            · by_cases hgt : v < u
              · have e1 : ¬ i.val < i1.val := by omega
                have e2 : i1.val < i.val := by omega
                simp [k1, ho1, e1, e2, lex, hlt, hgt, h2, k2]
              · have e1 : ¬ i.val < i1.val := by omega
                have e2 : ¬ i1.val < i.val := by omega
                have hih := ih us.length (by simp at hn; omega) x2 y3 us vs rfl h3 k3
                unfold adapted.cmp_adapted_loop at hih
                simp [adapted.cmp_adapted_loop.body] at hih
                simp [k1, ho1, e1, e2, lex, hlt, hgt]
                simpa using hih
  unfold adapted.cmp_adapted
  simp only [hx0, hy0, bind_ok]
  exact main _ x0 y0 _ _ rfl hrx0 hry0

theorem partial_cmp : partial_cmp_spec := by
  intro I hL a b hva hvb
  simp [adapted.partial_cmp_adapted, cmp I hL a b hva hvb]

theorem is_disjoint : is_disjoint_spec := by
  intro I hL a b hva hvb
  obtain ⟨it, h1, h2⟩ := intersection I hL a b hva hvb
  obtain ⟨o, it', k1, k2, _⟩ := intersection_next I hL it _ h2
  simp only [adapted.is_disjoint_adapted, h1, k1, bind_ok]
  congr 1
  have := It.enum_nil (elems a ∩ elems b)
  cases o with
  | none =>
    simp at k2
    have : elems a ∩ elems b = ∅ := by
      rw [← It.enum_nil]; cases h : enum (elems a ∩ elems b) <;> simp_all
    simp [core.option.Option.is_none, this]
  | some i =>
    simp at k2
    have : elems a ∩ elems b ≠ ∅ := by
      intro h; rw [← It.enum_nil] at h; rw [h] at k2; simp at k2
    simp [core.option.Option.is_none, this]

theorem cmp_laws : cmp_laws_spec := by
  refine ⟨?_, ?_, ?_⟩
  · intro S T; rw [It.lex_eq_iff, It.enum_inj]
  · intro S T; exact It.lex_swap _ _
  · intro S T U h1 h2; exact It.lex_trans _ _ _ h1 h2

end BitSetProofs
