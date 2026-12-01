module

@[expose] public section

namespace StrsimSpec

/-- Count positions at which the observed comparison returns true. Only paired
    positions contribute, even when the lengths differ. -/
def mismatchCount (different : α → β → Bool) : List α → List β → Nat
  | x :: xs, y :: ys => (if different x y then 1 else 0) + mismatchCount different xs ys
  | _, _ => 0

/-- A missing value denotes the Rust `DifferentLengthArgs` error. -/
def hamming (different : α → β → Bool) (xs : List α) (ys : List β) : Option Nat :=
  if xs.length = ys.length then some (mismatchCount different xs ys) else none

/-- Distance between the first `i` and `j` elements on the domain
    `i ≤ a.length`, `j ≤ b.length`. -/
def levenshtein [DecidableEq α] (a b : List α) : Nat → Nat → Nat
  | 0, j => j
  | i + 1, 0 => i + 1
  | i + 1, j + 1 =>
    min (levenshtein a b (i + 1) j + 1)
      (min (levenshtein a b i j + (if a[i]? = b[j]? then 0 else 1))
        (levenshtein a b i (j + 1) + 1))
termination_by i j => i + j

theorem levenshtein_le_sum [DecidableEq α] (a b : List α) (i j : Nat) :
    levenshtein a b i j ≤ i + j := by
  induction i generalizing j with
  | zero => simp [levenshtein]
  | succ i ih =>
    cases j with
    | zero => simp [levenshtein]
    | succ j =>
      rw [levenshtein]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _)
        (by have := ih (j + 1); omega))

theorem levenshtein_le_max [DecidableEq α] (a b : List α) (i j : Nat) :
    levenshtein a b i j ≤ max i j := by
  induction i generalizing j with
  | zero => simp [levenshtein]
  | succ i ih =>
    cases j with
    | zero => simp [levenshtein]
    | succ j =>
      rw [levenshtein]
      apply Nat.le_trans (Nat.min_le_right _ _)
      apply Nat.le_trans (Nat.min_le_left _ _)
      have h := ih j
      split <;> omega

/-- Optimal string alignment prefix distance on the same domain. -/
def osa [DecidableEq α] (a b : List α) : Nat → Nat → Nat
  | 0, j => j
  | i + 1, 0 => i + 1
  | i + 1, j + 1 =>
    let ordinary := min (osa a b (i + 1) j + 1)
      (min (osa a b i j + (if a[i]? = b[j]? then 0 else 1))
        (osa a b i (j + 1) + 1))
    match i, j with
    | k + 1, l + 1 =>
      if a[k + 1]? = b[l]? ∧ a[k]? = b[l + 1]? then min ordinary (osa a b k l + 1)
      else ordinary
    | _, _ => ordinary
termination_by i j => i + j

end StrsimSpec
