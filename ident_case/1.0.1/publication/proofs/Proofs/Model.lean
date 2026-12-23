import IdentCaseSpec
import Proofs.Basic

/-!
# Bridges between proof-side helper functions and the frozen specification

Pure list lemmas (no generated code): the byte helpers used in the loop specs equal
the specification's byte functions, the left-to-right Pascal fold equals the
specification's `splitOn`-based `pascalField`, and the snake output is built
prefix by prefix.
-/

open IdentCaseSpec

namespace IdentCaseProofs

theorem lowerB_eq (b : Nat) : lowerB b = asciiLower b := by
  by_cases h : 65 ≤ b ∧ b ≤ 90 <;> simp_all [lowerB, asciiLower, isAsciiUpper, inRange]

theorem upperB_eq (b : Nat) : upperB b = asciiUpper b := by
  by_cases h : 97 ≤ b ∧ b ≤ 122 <;> simp_all [upperB, asciiUpper, isAsciiLower, inRange]

theorem startB_eq (b : Nat) : startB b = !isCont b := by
  rcases Nat.lt_or_ge b 128 with h | h
  · have : ¬ 128 ≤ b := by omega
    simp [startB, isCont, inRange, h, this]
  · rcases Nat.lt_or_ge b 192 with h' | h'
    · have : ¬ b < 128 := by omega
      have : ¬ 192 ≤ b := by omega
      have : b ≤ 191 := by omega
      simp [startB, isCont, inRange, *]
    · have : ¬ b < 128 := by omega
      have : ¬ b ≤ 191 := by omega
      simp [startB, isCont, inRange, *]

theorem dashB_eq (s : List Nat) : s.map dashB = replaceByte underscore hyphen s := by
  simp only [replaceByte, underscore, hyphen]
  congr 1; funext b; by_cases h : b = 95 <;> simp [dashB, h]

theorem map_lowerB (s : List Nat) : s.map lowerB = s.map asciiLower := by
  congr 1; funext b; exact lowerB_eq b

theorem map_upperB (s : List Nat) : s.map upperB = s.map asciiUpper := by
  congr 1; funext b; exact upperB_eq b

/-! ## PascalCase as a left-to-right fold -/

/-- One step of the release `chars` loop with the `capitalize` flag. -/
def pstep (st : List Nat × Bool) (x : Nat) : List Nat × Bool :=
  if x = 95 then (st.1, true)
  else if st.2 then (st.1 ++ [asciiUpper x], false)
  else (st.1 ++ [x], st.2)

theorem pfold_acc (l : List Nat) (acc : List Nat) (cap : Bool) :
    (l.foldl pstep (acc, cap)) = (acc ++ (l.foldl pstep ([], cap)).1, (l.foldl pstep ([], cap)).2) := by
  induction l generalizing acc cap with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, pstep]
    by_cases hx : x = 95
    · simp only [hx, ite_true]; exact ih acc true
    · simp only [hx, ite_false]
      cases cap
      · simp only [Bool.false_eq_true, ite_false, List.nil_append]
        rw [ih (acc ++ [x]) false, ih [x] false]; simp
      · simp only [ite_true, List.nil_append]
        rw [ih (acc ++ [asciiUpper x]) false, ih [asciiUpper x] false]; simp

@[simp] theorem upperHead_nil : upperHead [] = [] := rfl
@[simp] theorem upperHead_cons (b : Nat) (t : List Nat) : upperHead (b :: t) = asciiUpper b :: t := rfl
@[simp] theorem lowerHead_nil : lowerHead [] = [] := rfl
@[simp] theorem lowerHead_cons (b : Nat) (t : List Nat) : lowerHead (b :: t) = asciiLower b :: t := rfl

/-- The fold output, described through `splitOn`: the first piece is capitalized
only when the flag is set, all later pieces are capitalized. -/
def pieceOut (cap : Bool) (l : List Nat) : List Nat :=
  match l.splitOn underscore with
  | [] => []
  | p :: rest => (if cap then upperHead p else p) ++ rest.flatMap upperHead

theorem pfold_eq (l : List Nat) (cap : Bool) :
    (l.foldl pstep ([], cap)).1 = pieceOut cap l := by
  induction l generalizing cap with
  | nil => cases cap <;> simp [pieceOut, List.splitOn_nil]
  | cons x t ih =>
    rw [List.foldl_cons]
    obtain ⟨p, rest, hsp⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil underscore t)
    by_cases hx : x = 95
    · subst hx
      have hsplit : (95 :: t).splitOn underscore = [] :: t.splitOn underscore := by
        rw [List.splitOn_cons_eq_ite_modifyHead]; simp [underscore]
      simp only [pstep, ite_true]
      rw [pfold_acc, ih true]
      simp only [pieceOut]
      rw [hsplit, hsp]
      cases cap <;> simp [List.flatMap_cons]
    · have hsplit : (x :: t).splitOn underscore = (x :: p) :: rest := by
        rw [List.splitOn_cons_eq_ite_modifyHead, hsp]; simp [hx, underscore]
      simp only [pstep, hx, ite_false]
      cases cap
      · simp only [Bool.false_eq_true, ite_false]
        rw [pfold_acc, ih false]
        simp only [pieceOut]; rw [hsplit, hsp]; simp
      · simp only [ite_true]
        rw [pfold_acc, ih false]
        simp only [pieceOut]; rw [hsplit, hsp]; simp

theorem pfold_pascalField (l : List Nat) : (l.foldl pstep ([], true)).1 = pascalField l := by
  rw [pfold_eq]
  obtain ⟨p, rest, hsp⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil underscore l)
  simp [pieceOut, pascalField, hsp]

theorem pfold_length (l : List Nat) (acc : List Nat) (cap : Bool) :
    (l.foldl pstep (acc, cap)).1.length ≤ acc.length + l.length := by
  induction l generalizing acc cap with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, pstep, List.length_cons]
    split
    · have := ih acc true; simp at this ⊢; omega
    · split
      · have := ih (acc ++ [asciiUpper x]) false; simp at this ⊢; omega
      · have := ih (acc ++ [x]) cap; simp at this ⊢; omega

/-! ## SnakeCase prefix construction -/

/-- The bytes emitted for byte `b` at offset `i` of `s`. -/
def snakeOut (U : List Nat → Nat → Bool) (s : List Nat) (bi : Nat × Nat) : List Nat :=
  (if snakeSep U s bi.2 bi.1 then [underscore] else []) ++ [asciiLower bi.1]

/-- Output for the first `n` bytes of `s`. -/
def snakeUpto (U : List Nat → Nat → Bool) (s : List Nat) (n : Nat) : List Nat :=
  (s.zipIdx.take n).flatMap (snakeOut U s)

theorem snakeUpto_zero (U : List Nat → Nat → Bool) (s : List Nat) : snakeUpto U s 0 = [] := by
  simp [snakeUpto]

theorem snakeUpto_full (U : List Nat → Nat → Bool) (s : List Nat) :
    snakeUpto U s s.length = snakeBytes U s := by
  simp only [snakeUpto, snakeBytes]
  rw [List.take_of_length_le (by simp)]
  rfl

theorem snakeUpto_succ (U : List Nat → Nat → Bool) (s : List Nat) (n : Nat) (h : n < s.length) :
    snakeUpto U s (n + 1) = snakeUpto U s n ++ snakeOut U s (s[n], n) := by
  simp only [snakeUpto]
  have hz : n < s.zipIdx.length := by simpa using h
  rw [List.take_succ, List.getElem?_eq_getElem hz]
  simp [List.getElem_zipIdx]

theorem snakeUpto_length (U : List Nat → Nat → Bool) (s : List Nat) (n : Nat) (h : n ≤ s.length) :
    (snakeUpto U s n).length ≤ 2 * n := by
  induction n with
  | zero => simp [snakeUpto_zero]
  | succ k ih =>
    rw [snakeUpto_succ U s k (by omega)]
    have := ih (by omega)
    simp only [snakeOut, List.length_append]
    split <;> simp <;> omega

/-- Model fact S3 (`SnakeLengthBound`), proved. -/
theorem snakeLengthBound : SnakeLengthBound := by
  intro U s
  rw [← snakeUpto_full]
  exact snakeUpto_length U s s.length le_rfl

end IdentCaseProofs
