import Std

namespace HeckSpec

/-- Classification of an alphanumeric scalar in one run: 0 for uncased,
1 for lowercase and 2 for uppercase. Unicode classification is a separate
obligation for the adapter that supplies the classes. -/
def validClasses (classes : List Nat) : Prop :=
  ∀ c ∈ classes, c ≤ 2

/-- Natural-number encoding of the most recent cased scalar. -/
def precedingCase (before : List Nat) : Nat :=
  ((before.filter (fun c => c == 1 || c == 2)).getLast?).getD 0

/-- Cut just before the head of the suffix. The prefix is represented by
its nearest earlier cased scalar. Only the immediate successor is examined. -/
def cutBefore (earlier current : Nat) (tail : List Nat) : Bool :=
  current == 2 && (earlier == 1 || (earlier == 2 && tail.head? == some 1))

/-- Length of the prefix ending just before the first cut, or of the entire
suffix if no cut exists. Its first argument summarizes text before the suffix. -/
def nextBoundary_aux (earlier : Nat) : List Nat → Nat
  | [] => 0
  | c :: tail =>
    if cutBefore earlier c tail then 0
    else 1 + nextBoundary_aux (if c == 1 || c == 2 then c else earlier) tail

/-- End index of the first word starting at a valid scalar index in the run. -/
def nextBoundary (classes : List Nat) (start : Nat) : Nat :=
  start + nextBoundary_aux 0 (classes.drop start)

/-- A cut at an index described solely by its left and right context. -/
def isBoundary (classes : List Nat) (i : Nat) : Bool :=
  match classes.drop i with
  | [] => false
  | c :: tail => cutBefore (precedingCase (classes.take i)) c tail

/-- Specification of a complete partition. Every internal endpoint is a cut,
and no cut is omitted. The chain starts at zero and ends at the run length. -/
inductive SpanChain (classes : List Nat) : Nat → List (Nat × Nat) → Prop
  | nil : SpanChain classes classes.length []
  | cons {start stop rest} (progress : start < stop) (bounded : stop ≤ classes.length)
      (interior : ∀ i, start < i → i < stop → isBoundary classes i = false)
      (endpoint : stop = classes.length ∨ isBoundary classes stop = true)
      (remaining : SpanChain classes stop rest) :
      SpanChain classes start ((start, stop) :: rest)

abbrev IsWordPartition (classes : List Nat) (spans : List (Nat × Nat)) : Prop :=
  SpanChain classes 0 spans

private theorem precedingCase_snoc (before : List Nat) (c : Nat) :
    precedingCase (before ++ [c]) = (if c == 1 || c == 2 then c else precedingCase before) := by
  by_cases h : (c == 1 || c == 2) = true <;> simp [precedingCase, h]

private def FirstCut (classes : List Nat) (pos stop : Nat) : Prop :=
  pos ≤ stop ∧ stop ≤ classes.length ∧
  (∀ i, pos ≤ i → i < stop → isBoundary classes i = false) ∧
  (stop = classes.length ∨ isBoundary classes stop = true)

private theorem nextBoundary_aux_firstCut (classes tail : List Nat) (pos : Nat)
    (within : pos ≤ classes.length) (suffix : classes.drop pos = tail) :
    FirstCut classes pos (pos + nextBoundary_aux (precedingCase (classes.take pos)) tail) := by
  induction tail generalizing pos with
  | nil =>
    have := List.drop_eq_nil_iff.mp suffix
    simp [nextBoundary_aux, FirstCut, show pos = classes.length by omega]
    intro i h₁ h₂
    omega
  | cons c tail ih =>
    have hpos : pos < classes.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.drop_eq_nil_iff.mpr h] at suffix
      cases suffix
    have split := List.drop_eq_getElem_cons hpos
    rw [suffix] at split
    obtain ⟨hc, ht⟩ := List.cons.inj split
    have hmode : precedingCase (classes.take (pos + 1)) =
        (if c == 1 || c == 2 then c else precedingCase (classes.take pos)) := by
      rw [List.take_succ_eq_append_getElem hpos, ← hc, precedingCase_snoc]
    have hcut : isBoundary classes pos = cutBefore (precedingCase (classes.take pos)) c tail := by
      simp [isBoundary, suffix]
    by_cases H : cutBefore (precedingCase (classes.take pos)) c tail = true
    · simp [nextBoundary_aux, H, FirstCut, within, hcut]
      intro i h₁ h₂
      omega
    · have step :=  ih (pos + 1) (by omega) ht.symm
      rw [hmode] at step
      simp only [nextBoundary_aux, H, Bool.false_eq_true, ↓reduceIte]
      rw [← Nat.add_assoc]
      obtain ⟨ha, hb, hi, he⟩ := step
      refine ⟨by omega, hb, ?_, he⟩
      intro i hlo hhi
      by_cases eq : i = pos
      · subst i
        simpa [hcut] using Bool.eq_false_iff.mpr H
      · exact hi i (by omega) hhi

/-- Resetting history at the first word or an actual cut computes the unique
next positional cut. The proof handles arbitrary run lengths and uncased
scalars and establishes forward progress. -/
theorem nextBoundary_spec (classes : List Nat) (start : Nat)
    (within : start < classes.length)
    (validStart : start = 0 ∨ isBoundary classes start = true) :
    start < nextBoundary classes start ∧ nextBoundary classes start ≤ classes.length ∧
    (∀ i, start < i → i < nextBoundary classes start → isBoundary classes i = false) ∧
    (nextBoundary classes start = classes.length ∨ isBoundary classes (nextBoundary classes start) = true) := by
  let c := classes[start]
  let tail := classes.drop (start + 1)
  have split : classes.drop start = c :: tail := List.drop_eq_getElem_cons within
  have hmode : precedingCase (classes.take (start + 1)) = (if c == 1 || c == 2 then c else 0) := by
    rw [List.take_succ_eq_append_getElem within, precedingCase_snoc]
    rcases validStart with h | h
    · subst start
      simp [precedingCase, c]
    · simp [isBoundary, split, cutBefore] at h
      simp [c, show c = 2 from h.1]
  have step :=  nextBoundary_aux_firstCut classes tail (start + 1) (by omega) rfl
  rw [hmode] at step
  have hnext : nextBoundary classes start =
      start + 1 + nextBoundary_aux (if c == 1 || c == 2 then c else 0) tail := by
    simp [nextBoundary, split, nextBoundary_aux, cutBefore, Nat.add_assoc]
  rw [hnext]
  obtain ⟨ha, hb, hi, he⟩ := step
  exact ⟨by omega, hb, fun i hlo hhi => hi i hlo hhi, he⟩

/-- There is at most one partition satisfying the positional contract. -/
theorem SpanChain.unique {classes : List Nat} {start : Nat} {xs ys : List (Nat × Nat)}
    (hx : SpanChain classes start xs) (hy : SpanChain classes start ys) : xs = ys := by
  induction hx generalizing ys with
  | nil =>
    cases hy with
    | nil => rfl
    | cons progress bounded => omega
  | @cons a b rest hab hb hi he _ ih =>
    cases hy with
    | nil => omega
    | @cons _ d _ had hd hj hf tail =>
      have eq : b = d := by
        have before : ¬ b < d := by
          intro h
          rcases he with e | e
          · omega
          · rw [hj b hab h] at e
            contradiction
        have after : ¬ d < b := by
          intro h
          rcases hf with e | e
          · omega
          · rw [hi d had h] at e
            contradiction
        omega
      subst d
      rw [ih tail]

end HeckSpec
