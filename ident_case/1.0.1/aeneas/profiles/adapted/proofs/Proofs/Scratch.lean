import IdentCaseSpec
open IdentCaseSpec

-- The generated eq_2 covers only a singleton. Use eq_def for arbitrary suffixes.
example (a : Nat) (h : a < 128) (r : List Nat) : utf8Valid (a :: r) = utf8Valid r := by
  rw [utf8Valid.eq_def]; simp [h]
example (b c1 : Nat) (r : List Nat) (hb : ¬ b < 128) (h2 : inRange 194 223 b = true) (hc : isCont c1 = true) :
    utf8Valid (b :: c1 :: r) = utf8Valid r := by
  rw [utf8Valid.eq_def]; simp [hb, h2, hc]
