import Proofs.Secondary

/-!
# S5 and S6: round trips between field and variant styles (model facts)

For a classifier that agrees with ASCII uppercase on ASCII bytes, snake-casing an ASCII
list is the local rule `snakeLocal`; the round trips then follow by list algebra.
-/

open IdentCaseSpec

namespace IdentCaseProofs

/-- Snake output of one non-initial byte under the ASCII classifier. -/
def snakeTail (c : Nat) : List Nat :=
  (if !isCont c && isAsciiUpper c then [underscore] else []) ++ [asciiLower c]

/-- Snake-casing with the ASCII classifier, stated locally. -/
def snakeLocal : List Nat → List Nat
  | [] => []
  | b :: t => asciiLower b :: t.flatMap snakeTail

theorem flatMap_zipIdx_fst (t : List Nat) (k : Nat) (f : Nat → List Nat) :
    (t.zipIdx k).flatMap (fun bi => f bi.1) = t.flatMap f := by
  have : (t.zipIdx k).flatMap (fun bi => f bi.1) = ((t.zipIdx k).map Prod.fst).flatMap f := by
    rw [List.flatMap_map]
  rw [this, List.zipIdx_map_fst]

theorem snake_asciiUpperAt (p : List Nat) : snakeBytes asciiUpperAt p = snakeLocal p := by
  have e : snakeBytes asciiUpperAt p = p.zipIdx.flatMap (fun bi =>
      (if decide (0 < bi.2) && !isCont bi.1 && isAsciiUpper bi.1 then [underscore] else []) ++
        [asciiLower bi.1]) := by
    unfold snakeBytes
    apply List.flatMap_congr
    intro bi hbi
    have hb : p[bi.2]? = some bi.1 := List.mem_zipIdx_iff_getElem?.mp hbi
    simp [snakeSep, asciiUpperAt, hb]
  rw [e]
  cases p with
  | nil => rfl
  | cons b t =>
    simp only [List.zipIdx_cons, List.flatMap_cons, snakeLocal]
    have h0 : (decide (0 < 0) && !isCont b && isAsciiUpper b) = false := by simp
    rw [h0]
    simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append, List.cons.injEq,
      true_and]
    have hc : (t.zipIdx (0 + 1)).flatMap (fun bi =>
        (if decide (0 < bi.2) && !isCont bi.1 && isAsciiUpper bi.1 then [underscore] else []) ++
          [asciiLower bi.1]) = (t.zipIdx (0 + 1)).flatMap (fun bi => snakeTail bi.1) := by
      apply List.flatMap_congr
      intro bi hbi
      have : 1 ≤ bi.2 := by simpa using List.le_snd_of_mem_zipIdx hbi
      have h1 : decide (0 < bi.2) = true := by simp; omega
      simp [snakeTail, h1]
    rw [hc, flatMap_zipIdx_fst]

/-- On an all-ASCII list, an ASCII-agreeing classifier gives the local rule. -/
theorem snake_ascii (U : List Nat → Nat → Bool) (hU : AgreesWithAsciiOnAscii U) (p : List Nat)
    (hp : ∀ x ∈ p, x < 128) : snakeBytes U p = snakeLocal p := by
  rw [← snake_asciiUpperAt]
  apply snakeBytes_congr
  intro i b hb
  rw [hU p i b hb (hp b (List.mem_of_getElem? hb))]
  simp [asciiUpperAt, hb]

theorem intercalate_cons (x : Nat) (a : List Nat) (l : List (List Nat)) :
    [x].intercalate (a :: l) = a ++ l.flatMap (fun seg => x :: seg) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.intercalate_cons_cons, ih]; simp

/-- Bytes of a well-formed snake segment tail are lowercase letters or digits. -/
def lowDig (c : Nat) : Bool := isAsciiLower c || isAsciiDigit c

theorem lowDig_props (c : Nat) (h : lowDig c = true) :
    c < 128 ∧ isAsciiUpper c = false ∧ isCont c = false ∧ asciiLower c = c ∧ c ≠ 95 := by
  simp only [lowDig, isAsciiLower, isAsciiDigit, isAsciiUpper, isCont, asciiLower, inRange,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨by omega, ?_, ?_, ?_, by omega⟩
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · split_ifs <;> simp_all <;> omega

theorem flatMap_snakeTail_lowDig (t : List Nat) (h : t.all lowDig = true) :
    t.flatMap snakeTail = t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨_, hu, hc, hl, _⟩ := lowDig_props x h.1
    simp [snakeTail, hu, hl, ih h.2]

theorem lower_upper (b : Nat) (h : isAsciiLower b = true) :
    asciiLower (asciiUpper b) = b ∧ isAsciiUpper (asciiUpper b) = true ∧
      isCont (asciiUpper b) = false ∧ asciiUpper b < 128 := by
  simp only [isAsciiLower, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [asciiLower, asciiUpper, isAsciiUpper, isAsciiLower, isCont, inRange, h,
    Bool.and_eq_true, decide_eq_true_eq, and_self, ite_true, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  refine ⟨?_, ?_, ?_, by omega⟩
  · split_ifs <;> omega
  · omega
  · omega

/-- A well-formed snake segment. -/
def segOk (seg : List Nat) : Bool :=
  match seg with
  | [] => false
  | b :: t => isAsciiLower b && t.all fun c => isAsciiLower c || isAsciiDigit c

theorem segOk_cons {seg : List Nat} (h : segOk seg = true) :
    ∃ b t, seg = b :: t ∧ isAsciiLower b = true ∧ t.all lowDig = true := by
  cases seg with
  | nil => simp [segOk] at h
  | cons b t =>
    simp only [segOk, Bool.and_eq_true] at h
    exact ⟨b, t, rfl, h.1, by simpa [lowDig] using h.2⟩

theorem upperHead_snakeTail (seg : List Nat) (h : segOk seg = true) :
    (upperHead seg).flatMap snakeTail = underscore :: seg := by
  obtain ⟨b, t, rfl, hb, ht⟩ := segOk_cons h
  obtain ⟨h1, h2, h3, _⟩ := lower_upper b hb
  simp [snakeTail, h1, h2, h3, flatMap_snakeTail_lowDig t ht]

theorem upperHead_ascii (seg : List Nat) (h : segOk seg = true) : ∀ x ∈ upperHead seg, x < 128 := by
  obtain ⟨b, t, rfl, hb, ht⟩ := segOk_cons h
  intro x hx
  simp only [upperHead_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact (lower_upper b hb).2.2.2
  · exact (lowDig_props x (List.all_eq_true.mp ht x hx)).1

/-- S5. -/
theorem snakePascalRoundTrip : SnakePascalRoundTrip := by
  intro U hU s hs
  simp only [variantSpec, Option.some.injEq]
  have hall : ∀ seg ∈ s.splitOn underscore, segOk seg = true := by
    intro seg hseg; exact List.all_eq_true.mp hs seg hseg
  have hp : ∀ x ∈ pascalField s, x < 128 := by
    intro x hx
    simp only [pascalField, List.mem_flatMap] at hx
    obtain ⟨seg, hseg, hx⟩ := hx
    exact upperHead_ascii seg (hall seg hseg) x hx
  rw [snake_ascii U hU _ hp]
  obtain ⟨seg1, rest, hsp⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil underscore s)
  have h1 := hall seg1 (by rw [hsp]; simp)
  have hr : ∀ seg ∈ rest, segOk seg = true := fun seg h => hall seg (by rw [hsp]; simp [h])
  conv_rhs => rw [← List.intercalate_splitOn (xs := s) underscore, hsp, intercalate_cons]
  obtain ⟨b, t, rfl, hb, ht⟩ := segOk_cons h1
  obtain ⟨hlu, _, _, _⟩ := lower_upper b hb
  simp only [pascalField, hsp, List.flatMap_cons, upperHead_cons, List.cons_append, snakeLocal,
    hlu, List.flatMap_append, flatMap_snakeTail_lowDig t ht, List.cons.injEq, true_and]
  congr 1
  rw [List.flatMap_assoc]
  exact List.flatMap_congr (fun seg h => upperHead_snakeTail seg (hr seg h))

/-! ## S6 -/

theorem alnum_props (c : Nat) (h : isAsciiAlnum c = true) :
    c < 128 ∧ isCont c = false ∧ c ≠ 95 ∧ (isAsciiUpper c = false → asciiLower c = c) := by
  simp only [isAsciiAlnum, isAsciiUpper, isAsciiLower, isAsciiDigit, isCont, asciiLower, inRange,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨by omega, ?_, by omega, ?_⟩
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · intro hu; split_ifs <;> simp_all

theorem upper_lower (c : Nat) (h : isAsciiUpper c = true) :
    asciiUpper (asciiLower c) = c ∧ asciiLower c ≠ 95 := by
  simp only [isAsciiUpper, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [asciiLower, asciiUpper, isAsciiUpper, isAsciiLower, inRange, h, Bool.and_eq_true,
    decide_eq_true_eq, and_self, ite_true]
  constructor
  · split_ifs <;> omega
  · omega

theorem pfold_snakeTail (t acc : List Nat) (h : t.all isAsciiAlnum = true) :
    (t.flatMap snakeTail).foldl pstep (acc, false) = (acc ++ t, false) := by
  induction t generalizing acc with
  | nil => simp
  | cons x t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨_, hc, h95, hlow⟩ := alnum_props x h.1
    rw [List.flatMap_cons, List.foldl_append]
    by_cases hu : isAsciiUpper x = true
    · obtain ⟨hul, hl95⟩ := upper_lower x hu
      simp only [snakeTail, hc, hu, Bool.not_false, Bool.and_self, ite_true, List.cons_append,
        List.nil_append, List.foldl_cons, List.foldl_nil, pstep, underscore]
      simp only [ite_true, hl95, ite_false, Bool.false_eq_true, hul, List.nil_append]
      rw [ih _ h.2]; simp
    · have hu' : isAsciiUpper x = false := by simpa using hu
      simp only [snakeTail, hu', Bool.and_false, Bool.false_eq_true, ite_false, List.nil_append,
        List.foldl_cons, List.foldl_nil, pstep, h95, hlow hu']
      rw [ih _ h.2]; simp

/-- S6. -/
theorem pascalSnakeRoundTrip : PascalSnakeRoundTrip := by
  intro U hU s hs
  cases s with
  | nil => simp [isPascalIdent] at hs
  | cons b t =>
    simp only [isPascalIdent, Bool.and_eq_true] at hs
    have hb128 : b < 128 := by
      have := hs.1; simp only [isAsciiUpper, inRange, Bool.and_eq_true, decide_eq_true_eq] at this
      omega
    have hp : ∀ x ∈ b :: t, x < 128 := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hb128
      · exact (alnum_props x (List.all_eq_true.mp hs.2 x hx)).1
    rw [snake_ascii U hU _ hp, ← pfold_pascalField]
    simp only [snakeLocal, List.foldl_cons]
    obtain ⟨hul, hl95⟩ := upper_lower b hs.1
    simp only [pstep, hl95, ite_false, ite_true, List.nil_append, hul]
    rw [pfold_snakeTail t [b] hs.2]
    rfl

end IdentCaseProofs
