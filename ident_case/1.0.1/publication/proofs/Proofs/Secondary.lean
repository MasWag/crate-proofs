import Proofs.Model

/-!
# Secondary specification properties (model facts)

Proofs of the frozen specification's optional properties S4 (`NoUnderscoreOutputs`),
S7 (`Idempotence`) and S8 (`AsciiClassifierIndependence`). They are statements about
the specification model only; combined with the exact API theorems of
`Proofs.Contracts` they transfer to the adapted functions' outputs.
-/

open IdentCaseSpec

namespace IdentCaseProofs

/-! ## Byte-map facts -/

theorem asciiLower_idem (b : Nat) : asciiLower (asciiLower b) = asciiLower b := by
  simp only [asciiLower, isAsciiUpper, inRange, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> omega

theorem asciiUpper_idem (b : Nat) : asciiUpper (asciiUpper b) = asciiUpper b := by
  simp only [asciiUpper, isAsciiLower, inRange, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> omega

theorem asciiUpper_ne_underscore (b : Nat) (h : b ≠ 95) : asciiUpper b ≠ 95 := by
  simp only [asciiUpper, isAsciiLower, inRange, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> omega

theorem asciiLower_props (b : Nat) (hb : b < 128) :
    asciiLower b < 128 ∧ isAsciiUpper (asciiLower b) = false := by
  simp only [asciiLower, isAsciiUpper, inRange, Bool.and_eq_true, decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  split_ifs <;> omega

/-! ## S4 -/

theorem pfold_no_underscore (l acc : List Nat) (cap : Bool) (h : 95 ∉ acc) :
    95 ∉ (l.foldl pstep (acc, cap)).1 := by
  induction l generalizing acc cap with
  | nil => simpa using h
  | cons x t ih =>
    simp only [List.foldl_cons, pstep]
    split
    · exact ih _ _ h
    · rename_i hx
      split
      · apply ih; simp [h, Ne.symm (asciiUpper_ne_underscore x hx)]
      · apply ih; simp [h, Ne.symm hx]

theorem pascalField_no_underscore (s : List Nat) : underscore ∉ pascalField s := by
  rw [← pfold_pascalField]; exact pfold_no_underscore s [] true (by simp)

/-- S4. -/
theorem noUnderscoreOutputs : NoUnderscoreOutputs := by
  refine ⟨pascalField_no_underscore, ?_⟩
  intro U s
  simp only [replaceByte, underscore, hyphen, List.mem_map, not_exists, not_and]
  intro b _ hb
  by_cases h : b = 95 <;> simp_all

/-! ## S7 -/

theorem upperHead_flatMap (ps : List (List Nat)) :
    upperHead (ps.flatMap upperHead) = ps.flatMap upperHead := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | nil => simpa using ih
    | cons b t => simp [asciiUpper_idem]

theorem splitOn_no_sep (t : List Nat) (h : underscore ∉ t) : t.splitOn underscore = [t] :=
  List.splitOn_eq_singleton h

/-- S7. -/
theorem idempotence : Idempotence := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s; simp [List.map_map, Function.comp_def, asciiLower_idem]
  · intro s; simp [List.map_map, Function.comp_def, asciiUpper_idem]
  · intro s
    conv_lhs => rw [pascalField, splitOn_no_sep _ (pascalField_no_underscore s)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact upperHead_flatMap _
  · intro U hU s hs
    -- every output byte is `_` or the ASCII lowercase of an input byte
    have hmem : ∀ x ∈ snakeBytes U s, x = underscore ∨ ∃ b ∈ s, x = asciiLower b := by
      intro x hx
      simp only [snakeBytes, List.mem_flatMap, List.mem_append] at hx
      obtain ⟨bi, hbi, hx⟩ := hx
      rcases hx with hx | hx
      · left; split at hx <;> simp_all
      · right; exact ⟨bi.1, List.fst_mem_of_mem_zipIdx hbi, by simpa using hx⟩
    -- an all-ASCII list without capitals is a fixed point of `snakeBytes U`
    have key : ∀ l : List Nat, (∀ x ∈ l, x < 128 ∧ isAsciiUpper x = false) →
        snakeBytes U l = l := by
      intro l hl
      have hsep : ∀ bi ∈ l.zipIdx, snakeOut U l bi = [bi.1] := by
        intro bi hbi
        have hb : l[bi.2]? = some bi.1 := List.mem_zipIdx_iff_getElem?.mp hbi
        have hbm : bi.1 ∈ l := List.fst_mem_of_mem_zipIdx hbi
        have hU' := hU l bi.2 bi.1 hb (hl bi.1 hbm).1
        have hlow : asciiLower bi.1 = bi.1 := by
          have := (hl bi.1 hbm).2; simp [asciiLower, this]
        simp [snakeOut, snakeSep, hU', (hl bi.1 hbm).2, hlow]
      have e : snakeBytes U l = l.zipIdx.flatMap (snakeOut U l) := rfl
      rw [e, List.flatMap_congr hsep]
      have e2 : ∀ m : List (Nat × Nat), m.flatMap (fun bi => [bi.1]) = m.map Prod.fst := by
        intro m; induction m with
        | nil => rfl
        | cons a m ih => simp [ih]
      rw [e2, List.zipIdx_map_fst]
    apply key
    intro x hx
    rcases hmem x hx with h | ⟨b, hb, rfl⟩
    · subst h; simp [underscore, isAsciiUpper, inRange]
    · have hb128 : b < 128 := by simpa using List.all_eq_true.mp hs b hb
      exact asciiLower_props b hb128

/-! ## S8 -/

theorem snakeBytes_congr (U V : List Nat → Nat → Bool) (s : List Nat)
    (h : ∀ i b, s[i]? = some b → U s i = V s i) : snakeBytes U s = snakeBytes V s := by
  unfold snakeBytes
  apply List.flatMap_congr
  intro bi hbi
  have hb : s[bi.2]? = some bi.1 := List.mem_zipIdx_iff_getElem?.mp hbi
  simp [snakeSep, h bi.2 bi.1 hb]

/-- S8. -/
theorem asciiClassifierIndependence : AsciiClassifierIndependence := by
  intro U hU r s hs
  have hc : snakeBytes U s = snakeBytes asciiUpperAt s := by
    apply snakeBytes_congr
    intro i b hb
    have hb128 : b < 128 := by simpa using List.all_eq_true.mp hs b (List.mem_of_getElem? hb)
    rw [hU s i b hb hb128]
    simp [asciiUpperAt, hb]
  cases r <;> simp [variantSpec, hc]

end IdentCaseProofs
