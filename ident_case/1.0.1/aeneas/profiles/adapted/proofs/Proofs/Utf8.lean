import Proofs.RoundTrip

/-!
# S9: UTF-8 preservation (model fact)

A valid UTF-8 byte list decomposes into encoded characters, each of which is either one
ASCII byte or a non-continuation lead byte `≥ 0x80` followed by continuation bytes, and
each of which is *neutral*: prefixing it to any list does not change validity. Every
output of the specification is a concatenation of neutral blocks.
-/

open IdentCaseSpec

namespace IdentCaseProofs

/-- Prefixing `w` does not change UTF-8 validity. -/
def Neutral (w : List Nat) : Prop := ∀ r, utf8Valid (w ++ r) = utf8Valid r

/-- Shape of one encoded character. -/
def Shape (c : List Nat) : Prop :=
  (∃ b, c = [b] ∧ b < 128) ∨
  (∃ l t, c = l :: t ∧ 128 ≤ l ∧ isCont l = false ∧ ∀ x ∈ t, isCont x = true)

def Good (c : List Nat) : Prop := Neutral c ∧ Shape c

theorem neutral_nil : Neutral [] := fun _ => rfl

theorem neutral_append {u v : List Nat} (hu : Neutral u) (hv : Neutral v) : Neutral (u ++ v) := by
  intro r; rw [List.append_assoc, hu, hv]

theorem neutral_ascii (a : Nat) (h : a < 128) : Neutral [a] := by
  intro r; change utf8Valid (a :: r) = _; rw [utf8Valid.eq_def]; simp [h]

theorem neutral_flatten (cs : List (List Nat)) (h : ∀ c ∈ cs, Neutral c) : Neutral cs.flatten := by
  induction cs with
  | nil => exact neutral_nil
  | cons c cs ih =>
    simp only [List.flatten_cons]
    exact neutral_append (h c (by simp)) (ih fun c' hc' => h c' (by simp [hc']))

theorem valid_of_neutral {w : List Nat} (h : Neutral w) : utf8Valid w = true := by
  have := h []; simpa [utf8Valid] using this

theorem cont_ge (x : Nat) (h : isCont x = true) : 128 ≤ x := by
  simp only [isCont, inRange, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- One multi-byte character at the front of valid UTF-8. -/
theorem lead_step (b : Nat) (rest : List Nat) (hb : ¬ b < 0x80) (h : utf8Valid (b :: rest) = true) :
    ∃ t r, rest = t ++ r ∧ t ≠ [] ∧ (∀ x ∈ t, isCont x = true) ∧ isCont b = false ∧
      utf8Valid r = true ∧ Neutral (b :: t) := by
  have hlt : ¬ b < 128 := hb
  match rest, h with
  | [], h => simp [utf8Valid, hb] at h
  | c1 :: rest1, h =>
    by_cases h2 : inRange 0xC2 0xDF b = true
    · have hh : isCont c1 = true ∧ utf8Valid rest1 = true := by
        rw [utf8Valid.eq_def] at h
        simpa [hb, h2] using h
      refine ⟨[c1], rest1, rfl, by simp, by simp [hh.1], ?_, hh.2, ?_⟩
      · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [isCont, inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      · intro r
        simp only [List.cons_append, List.nil_append]
        rw [utf8Valid.eq_def]
        simp [hb, h2, hh.1]
    · match rest1, h with
      | [], h => simp [utf8Valid, hb, h2] at h
      | c2 :: rest2, h =>
        by_cases e0 : b = 0xE0
        · subst e0
          have hh : inRange 0xA0 0xBF c1 = true ∧ isCont c2 = true ∧ utf8Valid rest2 = true := by
            rw [utf8Valid.eq_def] at h; simpa +decide using h
          have hc1 : isCont c1 = true := by
            have := hh.1; simp only [inRange, isCont, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; omega
          refine ⟨[c1, c2], rest2, rfl, by simp, by simp [hc1, hh.2.1], by decide, hh.2.2, ?_⟩
          intro r
          simp only [List.cons_append, List.nil_append]
          rw [utf8Valid.eq_def]
          simp +decide [hh.1, hh.2.1]
        · by_cases e1 : (inRange 0xE1 0xEC b || b == 0xEE || b == 0xEF) = true
          · have hh : isCont c1 = true ∧ isCont c2 = true ∧ utf8Valid rest2 = true := by
              rw [utf8Valid.eq_def] at h; simpa [hb, h2, e0, e1] using h
            refine ⟨[c1, c2], rest2, rfl, by simp, by simp [hh.1, hh.2.1], ?_, hh.2.2, ?_⟩
            · simp only [inRange, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e1
              simp only [isCont, inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            · intro r
              simp only [List.cons_append, List.nil_append]
              rw [utf8Valid.eq_def]
              simp [hb, h2, e0, e1, hh.1, hh.2.1]
          · by_cases ed : b = 0xED
            · subst ed
              have hh : inRange 0x80 0x9F c1 = true ∧ isCont c2 = true ∧ utf8Valid rest2 = true := by
                rw [utf8Valid.eq_def] at h; simpa +decide using h
              have hc1 : isCont c1 = true := by
                have := hh.1; simp only [inRange, isCont, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; omega
              refine ⟨[c1, c2], rest2, rfl, by simp, by simp [hc1, hh.2.1], by decide, hh.2.2, ?_⟩
              intro r
              simp only [List.cons_append, List.nil_append]
              rw [utf8Valid.eq_def]
              simp +decide [hh.1, hh.2.1]
            · match rest2, h with
              | [], h => simp [utf8Valid, hb, h2, e0, e1, ed] at h
              | c3 :: rest3, h =>
                by_cases f0 : b = 0xF0
                · subst f0
                  have hh : inRange 0x90 0xBF c1 = true ∧ isCont c2 = true ∧ isCont c3 = true ∧
                      utf8Valid rest3 = true := by
                      rw [utf8Valid.eq_def] at h
                      simpa +decide using h
                  have hc1 : isCont c1 = true := by
                    have := hh.1; simp only [inRange, isCont, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; omega
                  refine ⟨[c1, c2, c3], rest3, rfl, by simp, by simp [hc1, hh.2.1, hh.2.2.1], by decide,
                    hh.2.2.2, ?_⟩
                  intro r
                  simp only [List.cons_append, List.nil_append]
                  rw [utf8Valid.eq_def]
                  simp +decide [hh.1, hh.2.1, hh.2.2.1]
                · by_cases f1 : inRange 0xF1 0xF3 b = true
                  · have hh : isCont c1 = true ∧ isCont c2 = true ∧ isCont c3 = true ∧
                        utf8Valid rest3 = true := by simpa [utf8Valid, hb, h2, e0, e1, ed, f0, f1] using h
                    refine ⟨[c1, c2, c3], rest3, rfl, by simp, by simp [hh.1, hh.2.1, hh.2.2.1], ?_,
                      hh.2.2.2, ?_⟩
                    · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at f1
                      simp only [isCont, inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                    · intro r
                      simp only [List.cons_append, List.nil_append]
                      rw [utf8Valid.eq_def]
                      simp [hb, h2, e0, e1, ed, f0, f1, hh.1, hh.2.1, hh.2.2.1]
                  · by_cases f4 : b = 0xF4
                    · subst f4
                      have hh : inRange 0x80 0x8F c1 = true ∧ isCont c2 = true ∧ isCont c3 = true ∧
                          utf8Valid rest3 = true := by
                          rw [utf8Valid.eq_def] at h
                          simpa +decide using h
                      have hc1 : isCont c1 = true := by
                        have := hh.1; simp only [inRange, isCont, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; omega
                      refine ⟨[c1, c2, c3], rest3, rfl, by simp, by simp [hc1, hh.2.1, hh.2.2.1], by decide,
                        hh.2.2.2, ?_⟩
                      intro r
                      simp only [List.cons_append, List.nil_append]
                      rw [utf8Valid.eq_def]
                      simp +decide [hh.1, hh.2.1, hh.2.2.1]
                    · simp [utf8Valid, hb, h2, e0, e1, ed, f0, f1, f4] at h

/-- Decomposition of valid UTF-8 into good characters. -/
theorem decompose : ∀ (s : List Nat), utf8Valid s = true →
    ∃ cs : List (List Nat), s = cs.flatten ∧ ∀ c ∈ cs, Good c
  | [], _ => ⟨[], rfl, by simp⟩
  | b :: rest, h => by
    by_cases hb : b < 128
    · have hr : utf8Valid rest = true := by
        rw [utf8Valid.eq_def] at h
        simpa [hb] using h
      obtain ⟨cs, hcs, hg⟩ := decompose rest hr
      refine ⟨[b] :: cs, by simp [hcs], ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨neutral_ascii b hb, Or.inl ⟨b, rfl, hb⟩⟩
      · exact hg c hc
    · obtain ⟨t, r, rfl, htne, htc, hbc, hr, hn⟩ := lead_step b rest hb h
      have : r.length < (b :: (t ++ r)).length := by
        simp
      obtain ⟨cs, hcs, hg⟩ := decompose r hr
      refine ⟨(b :: t) :: cs, by simp [hcs], ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨hn, Or.inr ⟨b, t, rfl, by omega, hbc, htc⟩⟩
      · exact hg c hc
termination_by s => s.length

/-! ## Byte maps -/

/-- A byte map that fixes non-ASCII bytes and keeps ASCII bytes ASCII. -/
def AsciiMap (f : Nat → Nat) : Prop := (∀ b, 128 ≤ b → f b = b) ∧ (∀ b, b < 128 → f b < 128)

theorem good_map (f : Nat → Nat) (hf : AsciiMap f) (c : List Nat) (hc : Good c) : Neutral (c.map f) := by
  rcases hc.2 with ⟨b, rfl, hb⟩ | ⟨l, t, rfl, hl, _, ht⟩
  · exact neutral_ascii _ (hf.2 b hb)
  · have : (l :: t).map f = l :: t := by
      simp only [List.map_cons, hf.1 l hl, List.cons.injEq, true_and]
      simpa using List.map_congr_left (l := t) (f := f) (g := id) (fun x hx => hf.1 x (cont_ge x (ht x hx)))
    rw [this]; exact hc.1

theorem valid_map (f : Nat → Nat) (hf : AsciiMap f) (s : List Nat) (hs : utf8Valid s = true) :
    utf8Valid (s.map f) = true := by
  obtain ⟨cs, rfl, hg⟩ := decompose s hs
  rw [List.map_flatten]
  apply valid_of_neutral
  apply neutral_flatten
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨c0, hc0, rfl⟩ := hc
  exact good_map f hf c0 (hg c0 hc0)

theorem asciiMap_lower : AsciiMap asciiLower := by
  constructor <;> intro b hb <;>
    simp only [asciiLower, isAsciiUpper, inRange, Bool.and_eq_true, decide_eq_true_eq] <;>
    split_ifs <;> omega

theorem asciiMap_upper : AsciiMap asciiUpper := by
  constructor <;> intro b hb <;>
    simp only [asciiUpper, isAsciiLower, inRange, Bool.and_eq_true, decide_eq_true_eq] <;>
    split_ifs <;> omega

theorem asciiMap_dash : AsciiMap (fun b => if b == underscore then hyphen else b) := by
  constructor <;> intro b hb <;> simp only [underscore, hyphen, beq_iff_eq] <;> split_ifs <;> omega

/-! ## Snake insertion -/

theorem flatMap_single (t : List Nat) : t.flatMap (fun x => [x]) = t := by
  induction t with
  | nil => rfl
  | cons x t ih => simp [ih]

theorem neutral_ins (P : Bool) : Neutral (if P then [underscore] else []) := by
  split
  · exact neutral_ascii _ (by decide)
  · exact neutral_nil

theorem snake_neutral (P : Nat → Nat → Bool) (hP : ∀ i b, P i b = true → isCont b = false)
    (cs : List (List Nat)) (hg : ∀ c ∈ cs, Good c) (k : Nat) :
    Neutral ((cs.flatten.zipIdx k).flatMap (fun bi => (if P bi.2 bi.1 then [underscore] else []) ++
      [asciiLower bi.1])) := by
  induction cs generalizing k with
  | nil => exact neutral_nil
  | cons c cs ih =>
    simp only [List.flatten_cons, List.zipIdx_append, List.flatMap_append]
    refine neutral_append ?_ (ih (fun c' h => hg c' (by simp [h])) _)
    have hc := hg c (by simp)
    rcases hc.2 with ⟨b, rfl, hb⟩ | ⟨l, t, rfl, hl, _, ht⟩
    · simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact neutral_append (neutral_ins _) (neutral_ascii _ (asciiMap_lower.2 b hb))
    · simp only [List.zipIdx_cons, List.flatMap_cons]
      have htail : (t.zipIdx (k + 1)).flatMap (fun bi => (if P bi.2 bi.1 then [underscore] else []) ++
          [asciiLower bi.1]) = t := by
        rw [List.flatMap_congr (g := fun bi => [bi.1])]
        · exact (flatMap_zipIdx_fst t (k + 1) (fun x => [x])).trans (flatMap_single t)
        · intro bi hbi
          have hx := ht bi.1 (List.fst_mem_of_mem_zipIdx hbi)
          have hPf : P bi.2 bi.1 = false := by
            cases hp : P bi.2 bi.1
            · rfl
            · have := hP _ _ hp; rw [hx] at this; cases this
          simp [hPf, asciiMap_lower.1 _ (cont_ge _ hx)]
      rw [htail, asciiMap_lower.1 l hl, List.append_assoc, List.singleton_append]
      exact neutral_append (neutral_ins _) hc.1

theorem valid_snake (U : List Nat → Nat → Bool) (s : List Nat) (hs : utf8Valid s = true) :
    utf8Valid (snakeBytes U s) = true := by
  have e : snakeBytes U s = s.zipIdx.flatMap (fun bi =>
      (if snakeSep U s bi.2 bi.1 then [underscore] else []) ++ [asciiLower bi.1]) := rfl
  obtain ⟨cs, hcs, hg⟩ := decompose s hs
  have hP : ∀ i b, snakeSep U s i b = true → isCont b = false := by
    intro i b h; simp only [snakeSep, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact h.1.2
  rw [e]
  apply valid_of_neutral
  have := snake_neutral (fun i b => snakeSep U s i b) hP cs hg 0
  rw [← hcs] at this
  exact this

/-! ## PascalCase fold -/

theorem pfold_plain (t acc : List Nat) (ht : ∀ x ∈ t, x ≠ 95) :
    t.foldl pstep (acc, false) = (acc ++ t, false) := by
  induction t generalizing acc with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, pstep, ht x (by simp), ite_false, Bool.false_eq_true]
    rw [ih _ (fun y hy => ht y (by simp [hy]))]; simp

theorem pascal_char (c acc : List Nat) (cap : Bool) (hc : Good c) :
    ∃ d cap', c.foldl pstep (acc, cap) = (acc ++ d, cap') ∧ Neutral d := by
  rcases hc.2 with ⟨b, rfl, hb⟩ | ⟨l, t, rfl, hl, _, ht⟩
  · simp only [List.foldl_cons, List.foldl_nil, pstep]
    by_cases h95 : b = 95
    · exact ⟨[], true, by simp [h95], neutral_nil⟩
    · cases cap
      · exact ⟨[b], false, by simp [h95], neutral_ascii b hb⟩
      · exact ⟨[asciiUpper b], false, by simp [h95], neutral_ascii _ (asciiMap_upper.2 b hb)⟩
  · have hl95 : l ≠ 95 := by omega
    have ht95 : ∀ x ∈ t, x ≠ 95 := fun x hx => by have := cont_ge x (ht x hx); omega
    refine ⟨l :: t, false, ?_, hc.1⟩
    simp only [List.foldl_cons, pstep, hl95, ite_false]
    cases cap
    · simp only [Bool.false_eq_true, ite_false]; rw [pfold_plain t _ ht95]; simp
    · simp only [ite_true, asciiMap_upper.1 l hl]; rw [pfold_plain t _ ht95]; simp

theorem pascal_neutral (cs : List (List Nat)) (hg : ∀ c ∈ cs, Good c) (acc : List Nat) (cap : Bool)
    (ha : Neutral acc) : Neutral (cs.flatten.foldl pstep (acc, cap)).1 := by
  induction cs generalizing acc cap with
  | nil => simpa using ha
  | cons c cs ih =>
    simp only [List.flatten_cons, List.foldl_append]
    obtain ⟨d, cap', hd, hn⟩ := pascal_char c acc cap (hg c (by simp))
    rw [hd]
    exact ih (fun c' h => hg c' (by simp [h])) _ _ (neutral_append ha hn)

theorem valid_pascal (s : List Nat) (hs : utf8Valid s = true) : utf8Valid (pascalField s) = true := by
  rw [← pfold_pascalField]
  obtain ⟨cs, rfl, hg⟩ := decompose s hs
  exact valid_of_neutral (pascal_neutral cs hg [] true neutral_nil)

/-! ## First-byte lowercase -/

theorem valid_lowerHead (s : List Nat) (hs : utf8Valid s = true) : utf8Valid (lowerHead s) = true := by
  obtain ⟨cs, rfl, hg⟩ := decompose s hs
  cases cs with
  | nil => rfl
  | cons c cs =>
    have hc := hg c (by simp)
    have hrest : Neutral cs.flatten := neutral_flatten cs (fun c' h => (hg c' (by simp [h])).1)
    rcases hc.2 with ⟨b, rfl, hb⟩ | ⟨l, t, rfl, hl, _, _⟩
    · simp only [List.flatten_cons, List.cons_append, List.nil_append, lowerHead_cons]
      exact valid_of_neutral (neutral_append (neutral_ascii _ (asciiMap_lower.2 b hb)) hrest)
    · simp only [List.flatten_cons, List.cons_append, lowerHead_cons, asciiMap_lower.1 l hl]
      exact valid_of_neutral (neutral_append hc.1 hrest)

/-! ## S9 -/

theorem replaceByte_map (s : List Nat) :
    replaceByte underscore hyphen s = s.map (fun b => if b == underscore then hyphen else b) := rfl

/-- S9. -/
theorem utf8Preserved : Utf8Preserved := by
  constructor
  · intro U r s out hs h
    cases r <;> simp only [variantSpec, Option.some.injEq] at h
    · subst h; exact hs
    · subst h; exact valid_map _ asciiMap_lower s hs
    · subst h; exact hs
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact valid_lowerHead s hs
      · cases h
    · subst h; exact valid_snake U s hs
    · subst h; exact valid_map _ asciiMap_upper _ (valid_snake U s hs)
    · subst h; rw [replaceByte_map]; exact valid_map _ asciiMap_dash _ (valid_snake U s hs)
  · intro r s out hs h
    cases r <;> simp only [fieldSpec, Option.some.injEq] at h
    · subst h; exact hs
    · subst h; exact hs
    · subst h; exact valid_pascal s hs
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact valid_lowerHead _ (valid_pascal s hs)
      · cases h
    · subst h; exact hs
    · subst h; exact valid_map _ asciiMap_upper s hs
    · subst h; rw [replaceByte_map]; exact valid_map _ asciiMap_dash s hs

end IdentCaseProofs
