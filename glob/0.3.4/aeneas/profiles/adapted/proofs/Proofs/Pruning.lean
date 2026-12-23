import Proofs.Match

/-! Pruning soundness of the release matching algorithm.

`mfM`/`scanM` (the release `matches_from` with its `EntirePatternDoesntMatch`
pruning) is shown equivalent to `IM`, an exhaustive (non-pruning) search over the
same token list, for every well-formed token list (`WFT`: a `**` token only at the
start, after a literal `/`, or after another `**`) whose leading `**`, if any, is
entered at a separator context (`Adm`). -/

open glob

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace GlobProofs

/-- Separator context before index `k` of `s` (start context `fs`). -/
def ctxAt (fs : Bool) (s : List Nat) (k : Nat) : Bool :=
  if k = 0 then fs else decide (s[k - 1]? = some 47)

def wildRunM (o : MatchOptions) : Bool → List Nat → Bool
  | _, [] => true
  | fs, c :: w => !blockedM c fs o && wildRunM o (decide (c = 47)) w

def dotFreeM (o : MatchOptions) : Bool → List Nat → Bool
  | _, [] => true
  | fs, c :: w => !(fs && o.require_literal_leading_dot && decide (c = 46)) && dotFreeM o (decide (c = 47)) w

def condM (o : MatchOptions) (isRec fs : Bool) (w : List Nat) : Bool :=
  if isRec then dotFreeM o fs w else wildRunM o fs w

/-- Positions a `*` (`isRec = false`) or `**` (`isRec = true`) may stop at. -/
def starCond (o : MatchOptions) (isRec fs : Bool) (s : List Nat) (m : Nat) : Prop :=
  condM o isRec fs (s.take m) = true ∧ (isRec = true → (m = 0 ∨ s[m - 1]? = some 47 ∨ m = s.length))

/-- Exhaustive semantics of the release token list. -/
def IM (o : MatchOptions) : List MTok → Bool → List Nat → Prop
  | [], _, s => s = []
  | t :: r, fs, s =>
    if isStarM t then
      ∃ m ≤ s.length, starCond o (decide (t = .anyRec)) fs s m ∧ IM o r (ctxAt fs s m) (s.drop m)
    else match s with
      | [] => False
      | c :: s' => acceptsM t c fs o = true ∧ IM o r (decide (c = 47)) s'

def WFT : List MTok → Prop
  | [] => True
  | t :: r => WFT r ∧ (r.head? = some .anyRec → t = .char 47 ∨ t = .anyRec)

def Adm (T : List MTok) (fs : Bool) : Prop := T.head? = some .anyRec → fs = true

/-! ### Basic lemmas -/

theorem ctxAt_zero (fs : Bool) (s : List Nat) : ctxAt fs s 0 = fs := by simp [ctxAt]

theorem ctxAt_succ (fs : Bool) (c : Nat) (s : List Nat) (k : Nat) :
    ctxAt fs (c :: s) (k + 1) = ctxAt (decide (c = 47)) s k := by
  cases k with
  | zero => simp [ctxAt]
  | succ k => simp [ctxAt]

theorem ctxAt_drop (fs : Bool) (s : List Nat) (k m : Nat) :
    ctxAt (ctxAt fs s k) (s.drop k) m = ctxAt fs s (k + m) := by
  cases m with
  | zero => simp [ctxAt]
  | succ m =>
    simp only [ctxAt, Nat.add_succ_sub_one, Nat.add_zero, List.getElem?_drop]
    simp

theorem condM_take_mono (o : MatchOptions) (isRec : Bool) :
    ∀ (fs : Bool) (s : List Nat) (m M : Nat), m ≤ M → condM o isRec fs (s.take M) = true →
      condM o isRec fs (s.take m) = true := by
  intro fs s
  induction s generalizing fs with
  | nil => intro m M _ _; cases isRec <;> simp [condM, wildRunM, dotFreeM]
  | cons c s ih =>
    intro m M hle h
    cases m with
    | zero => cases isRec <;> simp [condM, wildRunM, dotFreeM]
    | succ m =>
      cases M with
      | zero => omega
      | succ M =>
        simp only [List.take_succ_cons, condM] at h ⊢
        have := ih (decide (c = 47)) m M (by omega)
        simp only [condM] at this
        cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte, wildRunM, dotFreeM, Bool.and_eq_true] at h ⊢ <;>
          exact ⟨h.1, this h.2⟩

theorem charsEq_47 (c : Nat) (cs : Bool) (h : charsEqM c 47 cs = true) : c = 47 := by
  unfold charsEqM at h
  split at h
  · simpa using h
  · split at h
    · simp only [decide_eq_true_eq] at h
      unfold lowerM at h; split at h <;> simp at h <;> omega
    · simpa using h

/-- Positions explored by the scan loop (`scanM`) started at context `fs` on `s`. -/
def explored (o : MatchOptions) (isRec fs : Bool) (s : List Nat) (m : Nat) : Prop :=
  m ≤ s.length ∧ (1 ≤ m ∨ s = []) ∧ starCond o isRec fs s m

theorem starCond_zero (o : MatchOptions) (isRec fs : Bool) (s : List Nat) : starCond o isRec fs s 0 := by
  refine ⟨?_, fun _ => Or.inl rfl⟩
  cases isRec <;> simp [condM, wildRunM, dotFreeM]

theorem starCond_cons (o : MatchOptions) (isRec fs : Bool) (c : Nat) (s : List Nat) (m : Nat) :
    starCond o isRec fs (c :: s) (m + 1) ↔
      (if isRec then !(fs && o.require_literal_leading_dot && decide (c = 46)) else !blockedM c fs o) = true ∧
      condM o isRec (decide (c = 47)) (s.take m) = true ∧
      (isRec = true → (m = 0 ∧ c = 47) ∨ (1 ≤ m ∧ s[m - 1]? = some 47) ∨ m = s.length) := by
  unfold starCond condM
  cases isRec
  · simp [wildRunM]
  · simp only [↓reduceIte, List.take_succ_cons, dotFreeM, Bool.and_eq_true, forall_const,
      List.length_cons, Nat.add_right_cancel_iff, Nat.add_sub_cancel]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h | h | h
      · omega
      · cases m with
        | zero => left; simpa using h
        | succ m => right; left; exact ⟨by omega, by simpa using h⟩
      · right; right; exact h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rcases h3 with ⟨rfl, rfl⟩ | ⟨hm, h⟩ | h
      · right; left; rfl
      · right; left
        cases m with
        | zero => omega
        | succ m => simpa using h
      · right; right; exact h

theorem explored_nil (o : MatchOptions) (isRec fs : Bool) (m : Nat) :
    explored o isRec fs [] m ↔ m = 0 := by
  constructor
  · rintro ⟨h, _, _⟩; simpa using h
  · rintro rfl; exact ⟨by simp, Or.inr rfl, starCond_zero o isRec fs []⟩

theorem explored_zero_cons (o : MatchOptions) (isRec fs : Bool) (c : Nat) (s : List Nat) :
    ¬ explored o isRec fs (c :: s) 0 := by
  rintro ⟨_, h, _⟩; simp at h

theorem explored_succ (o : MatchOptions) (isRec fs : Bool) (c : Nat) (s : List Nat) (m : Nat) :
    explored o isRec fs (c :: s) (m + 1) ↔
      (if isRec then !(fs && o.require_literal_leading_dot && decide (c = 46)) else !blockedM c fs o) = true ∧
      condM o isRec (decide (c = 47)) (s.take m) = true ∧ m ≤ s.length ∧
      (isRec = true → (m = 0 ∧ c = 47) ∨ (1 ≤ m ∧ s[m - 1]? = some 47) ∨ m = s.length) := by
  unfold explored
  rw [starCond_cons]
  simp only [List.length_cons, Nat.add_le_add_iff_right, Nat.le_add_left, true_or, true_and, reduceCtorEq, or_false]
  tauto

theorem explored_inner (o : MatchOptions) (isRec fs : Bool) (s : List Nat) (m : Nat) (hm : 1 ≤ m) :
    explored o isRec fs s m ↔ m ≤ s.length ∧ condM o isRec fs (s.take m) = true ∧
      (isRec = true → (s[m - 1]? = some 47 ∨ m = s.length)) := by
  unfold explored starCond
  constructor
  · rintro ⟨h1, _, h2, h3⟩
    refine ⟨h1, h2, fun hr => ?_⟩
    rcases h3 hr with h | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Or.inl hm, h2, fun hr => Or.inr (h3 hr)⟩

theorem explored_adm (o : MatchOptions) (isRec fs : Bool) (s : List Nat) (m : Nat) (r : List MTok)
    (hRec : r.head? = some .anyRec → isRec = true) (h : explored o isRec fs s m) :
    Adm r (ctxAt fs s m) ∨ s.drop m = [] := by
  obtain ⟨h1, h2, _, h3⟩ := h
  by_cases hr : r.head? = some .anyRec
  · rcases h3 (hRec hr) with h | h | h
    · subst h; rcases h2 with h2 | h2
      · omega
      · subst h2; right; rfl
    · left; intro _
      have : m ≠ 0 := by rintro rfl; rcases h2 with h2 | h2 <;> simp_all
      simp [ctxAt, this, h]
    · right; rw [h]; simp
  · left; intro h'; exact absurd h' hr

def passM (o : MatchOptions) (isRec fs : Bool) (c : Nat) : Bool :=
  if isRec then !(fs && o.require_literal_leading_dot && decide (c = 46)) else !blockedM c fs o

theorem explored_shift (o : MatchOptions) (isRec fs : Bool) (c : Nat) (s : List Nat) (m : Nat)
    (hpass : passM o isRec fs c = true) (hm : 1 ≤ m) :
    explored o isRec fs (c :: s) (m + 1) ↔ explored o isRec (decide (c = 47)) s m := by
  rw [explored_succ, explored_inner _ _ _ _ m hm]
  simp only [passM] at hpass
  simp only [hpass, true_and]
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨h3, h2, fun hr => ?_⟩
    rcases h4 hr with ⟨h, _⟩ | ⟨_, h⟩ | h
    · omega
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h1, fun hr => ?_⟩
    rcases h3 hr with h | h
    · exact Or.inr (Or.inl ⟨hm, h⟩)
    · exact Or.inr (Or.inr h)

theorem explored_one (o : MatchOptions) (isRec fs : Bool) (c : Nat) (s : List Nat) :
    explored o isRec fs (c :: s) 1 ↔ passM o isRec fs c = true ∧ (isRec = true → c = 47 ∨ s = []) := by
  rw [show (1 : Nat) = 0 + 1 from rfl, explored_succ]
  have hc : condM o isRec (decide (c = 47)) (s.take 0) = true := by
    cases isRec <;> simp [condM, wildRunM, dotFreeM]
  simp only [passM]
  constructor
  · rintro ⟨h1, _, _, h4⟩
    refine ⟨h1, fun hr => ?_⟩
    rcases h4 hr with ⟨_, h⟩ | ⟨h, _⟩ | h
    · exact Or.inl h
    · omega
    · exact Or.inr (List.length_eq_zero_iff.mp h.symm)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, hc, Nat.zero_le _, fun hr => ?_⟩
    rcases h2 hr with h | h
    · exact Or.inl ⟨rfl, h⟩
    · right; right; rw [h]; rfl

theorem passM_false_of_dot (o : MatchOptions) (isRec fs : Bool) (c : Nat)
    (hd : (fs && o.require_literal_leading_dot && decide (c = 46)) = true) : passM o isRec fs c = false := by
  cases isRec <;> simp_all [passM, blockedM]

theorem passM_false_of_sep (o : MatchOptions) (isRec fs : Bool) (c : Nat)
    (hs : (!isRec && o.require_literal_separator && decide (c = 47)) = true) : passM o isRec fs c = false := by
  cases isRec <;> simp_all [passM, blockedM]

theorem passM_true (o : MatchOptions) (isRec fs : Bool) (c : Nat)
    (hd : ¬ (fs && o.require_literal_leading_dot && decide (c = 46)) = true)
    (hs : ¬ (!isRec && o.require_literal_separator && decide (c = 47)) = true) : passM o isRec fs c = true := by
  cases isRec <;> cases fs <;> cases h1 : o.require_literal_separator <;>
    cases h2 : o.require_literal_leading_dot <;> simp_all [passM, blockedM]

theorem explored_pass (o : MatchOptions) (isRec fs : Bool) (c : Nat) (s : List Nat) (m : Nat)
    (h : explored o isRec fs (c :: s) m) : passM o isRec fs c = true := by
  cases m with
  | zero => exact absurd h (explored_zero_cons o isRec fs c s)
  | succ m => have := ((explored_succ o isRec fs c s m).mp h).1; simpa [passM] using this

set_option maxHeartbeats 4000000 in
theorem scan_spec (o : MatchOptions) (isRec : Bool) (r : List MTok)
    (hM : ∀ fs s, (Adm r fs ∨ s = []) → (mfM o r fs s = .Match ↔ IM o r fs s))
    (hRec : r.head? = some .anyRec → isRec = true) :
    ∀ (s : List Nat) (fs : Bool),
      (scanM o isRec r fs s = .Match → ∃ m, explored o isRec fs s m ∧ IM o r (ctxAt fs s m) (s.drop m)) ∧
      (scanM o isRec r fs s = .SubPatternDoesntMatch →
        ∀ m, explored o isRec fs s m → ¬ IM o r (ctxAt fs s m) (s.drop m)) ∧
      (scanM o isRec r fs s = .EntirePatternDoesntMatch → ∃ M, explored o isRec fs s M ∧
          mfM o r (ctxAt fs s M) (s.drop M) = .EntirePatternDoesntMatch ∧
          ∀ m < M, explored o isRec fs s m → ¬ IM o r (ctxAt fs s m) (s.drop m)) := by
  intro s
  induction s with
  | nil =>
    intro fs
    rw [scanM_nil]
    have hM0 := hM fs [] (Or.inr rfl)
    refine ⟨fun h => ⟨0, (explored_nil o isRec fs 0).mpr rfl, ?_⟩, fun h m hm => ?_,
      fun h => ⟨0, (explored_nil o isRec fs 0).mpr rfl, ?_, fun m hm => by omega⟩⟩
    · simpa [ctxAt] using hM0.mp h
    · rw [(explored_nil o isRec fs m).mp hm]
      simp only [ctxAt_zero, List.drop_zero]
      intro hi; rw [hM0.mpr hi] at h; cases h
    · simpa [ctxAt] using h
  | cons c s ih =>
    intro fs
    rw [scanM_cons]
    have hfs' : ∀ k, ctxAt fs (c :: s) (k + 1) = ctxAt (decide (c = 47)) s k := ctxAt_succ fs c s
    by_cases hd : (fs && o.require_literal_leading_dot && decide (c = 46)) = true
    · rw [if_pos hd]
      refine ⟨(fun h => by cases h), (fun _ m hm => ?_), (fun h => by cases h)⟩
      have := explored_pass o isRec fs c s m hm
      rw [passM_false_of_dot o isRec fs c hd] at this; cases this
    rw [if_neg hd]
    obtain ⟨ih1, ih2, ih3⟩ := ih (decide (c = 47))
    by_cases hr : (isRec && !decide (c = 47)) = true
    · rw [if_pos hr]
      have hrec : isRec = true := by simp_all
      have hc : c ≠ 47 := by simp_all
      have hpass : passM o isRec fs c = true := passM_true o isRec fs c hd (by subst hrec; simp)
      have hiff : ∀ m, explored o isRec fs (c :: s) (m + 1) ↔ explored o isRec (decide (c = 47)) s m := by
        intro m
        rcases Nat.eq_zero_or_pos m with h0 | hm
        · subst h0
          rw [explored_one]
          cases s with
          | nil => simp [hpass, explored_nil]
          | cons d s => simp [hpass, hrec, hc, explored_zero_cons]
        · exact explored_shift o isRec fs c s m hpass hm
      refine ⟨fun h => ?_, fun h m hm => ?_, fun h => ?_⟩
      · obtain ⟨m, hm, hi⟩ := ih1 h
        exact ⟨m + 1, (hiff m).mpr hm, by rw [hfs']; simpa using hi⟩
      · cases m with
        | zero => exact absurd hm (explored_zero_cons o isRec fs c s)
        | succ m => rw [hfs']; simpa using ih2 h m ((hiff m).mp hm)
      · obtain ⟨M, hM1, hM2, hM3⟩ := ih3 h
        refine ⟨M + 1, (hiff M).mpr hM1, by rw [hfs']; simpa using hM2, fun m hm hme => ?_⟩
        cases m with
        | zero => exact absurd hme (explored_zero_cons o isRec fs c s)
        | succ m => rw [hfs']; simpa using hM3 m (by omega) ((hiff m).mp hme)
    rw [if_neg hr]
    by_cases hs : (!isRec && o.require_literal_separator && decide (c = 47)) = true
    · rw [if_pos hs]
      refine ⟨(fun h => by cases h), (fun _ m hm => ?_), (fun h => by cases h)⟩
      have := explored_pass o isRec fs c s m hm
      rw [passM_false_of_sep o isRec fs c hs] at this; cases this
    rw [if_neg hs]
    have hpass := passM_true o isRec fs c hd hs
    have hrc : isRec = true → c = 47 := by intro h; subst h; simp_all
    have hiff : ∀ m, explored o isRec fs (c :: s) (m + 1) ↔ m = 0 ∨ (1 ≤ m ∧ explored o isRec (decide (c = 47)) s m) := by
      intro m
      rcases Nat.eq_zero_or_pos m with h0 | hm
      · subst h0
        rw [explored_one]
        simp only [hpass, true_and, true_or, iff_true]
        intro h; exact Or.inl (hrc h)
      · rw [explored_shift o isRec fs c s m hpass hm]
        constructor
        · intro h; exact Or.inr ⟨hm, h⟩
        · rintro (h | ⟨_, h⟩)
          · omega
          · exact h
    have hadm1 : Adm r (decide (c = 47)) ∨ s = [] := by
      left; intro hh
      have := hrc (hRec hh); simp [this]
    have hM1 := hM (decide (c = 47)) s hadm1
    have h1e : explored o isRec fs (c :: s) 1 := (hiff 0).mpr (Or.inl rfl)
    have hc1 : ctxAt fs (c :: s) 1 = decide (c = 47) := by simp [ctxAt]
    have hd1 : (c :: s).drop 1 = s := rfl
    cases htry : mfM o r (decide (c = 47)) s with
    | Match =>
      refine ⟨fun _ => ⟨1, h1e, by rw [hc1, hd1]; exact hM1.mp htry⟩, (fun h => by cases h), (fun h => by cases h)⟩
    | EntirePatternDoesntMatch =>
      refine ⟨(fun h => by cases h), (fun h => by cases h), fun _ => ⟨1, h1e, by rw [hc1, hd1]; exact htry, fun m hm hme => ?_⟩⟩
      have : m = 0 := by omega
      subst this; exact absurd hme (explored_zero_cons o isRec fs c s)
    | SubPatternDoesntMatch =>
      simp only []
      have hnot1 : ¬ IM o r (decide (c = 47)) s := fun hi => by rw [hM1.mpr hi] at htry; cases htry
      refine ⟨fun h => ?_, fun h m hm => ?_, fun h => ?_⟩
      · obtain ⟨m, hm, hi⟩ := ih1 h
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨1, h1e, by rw [hc1, hd1]; simpa [ctxAt] using hi⟩
        · exact ⟨m + 1, (hiff m).mpr (Or.inr ⟨by omega, hm⟩), by rw [hfs']; simpa using hi⟩
      · cases m with
        | zero => exact absurd hm (explored_zero_cons o isRec fs c s)
        | succ m =>
          rcases (hiff m).mp hm with h0 | ⟨hm1, hme⟩
          · subst h0; rw [hc1, hd1]; exact hnot1
          · rw [hfs']; simpa using ih2 h m hme
      · obtain ⟨M, hM1', hM2, hM3⟩ := ih3 h
        by_cases hM0 : M = 0
        · subst hM0
          have hsn : s = [] := by
            rcases hM1'.2.1 with h' | h'
            · omega
            · exact h'
          subst hsn
          simp [ctxAt] at hM2
          rw [hM2] at htry; cases htry
        refine ⟨M + 1, (hiff M).mpr (Or.inr ⟨by omega, hM1'⟩), by rw [hfs']; simpa using hM2, fun m hm hme => ?_⟩
        cases m with
        | zero => exact absurd hme (explored_zero_cons o isRec fs c s)
        | succ m =>
          rcases (hiff m).mp hme with h0 | ⟨hm1, hme'⟩
          · subst h0; rw [hc1, hd1]; exact hnot1
          · rw [hfs']; simpa using hM3 m (by omega) hme'

end GlobProofs

namespace GlobProofs

theorem starCond_iff_explored (o : MatchOptions) (isRec fs : Bool) (s : List Nat) (m : Nat) (hm : m ≤ s.length) :
    starCond o isRec fs s m ↔ m = 0 ∨ explored o isRec fs s m := by
  constructor
  · intro h
    by_cases h0 : m = 0
    · exact Or.inl h0
    · exact Or.inr ⟨hm, Or.inl (by omega), h⟩
  · rintro (rfl | h)
    · exact starCond_zero o isRec fs s
    · exact h.2.2

theorem getElem?_of_drop (s : List Nat) (k d : Nat) (u : List Nat) (h : s.drop k = d :: u) :
    s[k]? = some d ∧ s.drop (k + 1) = u ∧ k < s.length := by
  have hk : k < s.length := by
    by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hk] at h
  injection h with h1 h2
  exact ⟨by rw [List.getElem?_eq_getElem hk, h1], h2, hk⟩

set_option maxHeartbeats 8000000 in
theorem prune_main (o : MatchOptions) : ∀ (T : List MTok), WFT T → ∀ fs s, (Adm T fs ∨ s = []) →
    (mfM o T fs s = .Match ↔ IM o T fs s) ∧
    (mfM o T fs s = .EntirePatternDoesntMatch → ∀ k ≤ s.length, (Adm T (ctxAt fs s k) ∨ k = s.length) →
        ¬ IM o T (ctxAt fs s k) (s.drop k)) := by
  intro T
  induction T with
  | nil =>
    intro _ fs s _
    cases s <;> simp [mfM_nil, IM]
  | cons t r ih =>
    intro hwf fs s hadm
    obtain ⟨hwr, hhead⟩ := hwf
    have IH := ih hwr
    by_cases hst : isStarM t = true
    swap
    · -- non-wildcard token
      have hnot : ¬ (isStarM t = true) := hst
      rw [mfM_cons, if_neg hnot]
      have hIM : ∀ ps u, IM o (t :: r) ps u ↔ (match u with
          | [] => False
          | c :: u' => acceptsM t c ps o = true ∧ IM o r (decide (c = 47)) u') := by
        intro ps u; simp only [IM, hnot, Bool.false_eq_true, ↓reduceIte, if_false]
      have hacc47 : ∀ ps d, r.head? = some .anyRec → acceptsM t d ps o = true → d = 47 := by
        intro ps d hr ha
        rcases hhead hr with ht | ht
        · subst ht; exact charsEq_47 d o.case_sensitive (by simpa [acceptsM] using ha)
        · subst ht; simp [isStarM] at hst
      cases s with
      | nil =>
        refine ⟨by simp [hIM], fun _ k hk _ => ?_⟩
        have : k = 0 := by simpa using hk
        subst this; simp [hIM]
      | cons c s' =>
        have admr : ∀ ps, acceptsM t c ps o = true → Adm r (decide (c = 47)) ∨ s' = [] := by
          intro ps ha; left; intro hr; simp [hacc47 ps c hr ha]
        by_cases ha : acceptsM t c fs o = true
        · simp only [ha, ↓reduceIte]
          refine ⟨by rw [hIM]; simp only [ha, true_and]; exact (IH _ _ (admr fs ha)).1, fun h k hk hk2 => ?_⟩
          have hE := (IH _ _ (admr fs ha)).2 h
          cases k with
          | zero =>
            rw [ctxAt_zero, List.drop_zero, hIM]
            rintro ⟨_, hi⟩
            exact hE 0 (by simp) (by rcases admr fs ha with h1 | h1 <;> [left; right] <;> simp_all [ctxAt]) (by simpa [ctxAt] using hi)
          | succ k =>
            rw [ctxAt_succ, List.drop_succ_cons, hIM]
            cases hdk : s'.drop k with
            | nil => simp
            | cons d u =>
              rintro ⟨had, hi⟩
              obtain ⟨hsd, hdu, hkl⟩ := getElem?_of_drop s' k d u hdk
              have hctx : ctxAt (decide (c = 47)) s' (k + 1) = decide (d = 47) := by simp [ctxAt, hsd]
              apply hE (k + 1) (by omega)
              · by_cases hr : r.head? = some .anyRec
                · left; intro _; rw [hctx]; simp [hacc47 _ d hr had]
                · left; intro h'; exact absurd h' hr
              · rw [hctx, hdu]; exact hi
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [hIM]; simp [ha], fun h => by cases h⟩
    · -- wildcard token
      have hIM : ∀ ps u, IM o (t :: r) ps u ↔ ∃ m ≤ u.length, starCond o (decide (t = .anyRec)) ps u m ∧
          IM o r (ctxAt ps u m) (u.drop m) := by
        intro ps u; simp only [IM, hst, if_true]
      rw [mfM_cons, if_pos hst]
      generalize hisRec : decide (t = .anyRec) = isRec at hIM ⊢
      have hRec : r.head? = some .anyRec → isRec = true := by
        intro hr; rcases hhead hr with ht | ht
        · subst ht; simp [isStarM] at hst
        · rw [← hisRec, ht]; simp
      have hTrec : isRec = true → (t :: r).head? = some .anyRec := by
        intro h; rw [← hisRec] at h; simp at h; simp [h]
      have admr0 : Adm r fs ∨ s = [] := by
        rcases hadm with h | h
        · left; intro hr; exact h (hTrec (hRec hr))
        · right; exact h
      have hM_r : ∀ fs s, (Adm r fs ∨ s = []) → (mfM o r fs s = .Match ↔ IM o r fs s) := fun fs s a => (IH fs s a).1
      have hE_r := fun fs s a => (IH fs s a).2
      obtain ⟨SC1, SC2, SC3⟩ := scan_spec o isRec r hM_r hRec s fs
      have posAdm : ∀ m ≤ s.length, starCond o isRec fs s m → (Adm r (ctxAt fs s m) ∨ m = s.length) := by
        intro m hm hc
        by_cases hr : r.head? = some .anyRec
        · by_cases hm0 : m = 0
          · subst hm0; rcases admr0 with h1 | h1
            · left; rw [ctxAt_zero]; exact h1
            · right; simp [h1]
          · rcases hc.2 (hRec hr) with h | h | h
            · exact absurd h hm0
            · left; intro _; simp [ctxAt, hm0, h]
            · right; exact h
        · left; intro h'; exact absurd h' hr
      have farAdm : ∀ M, explored o isRec fs s M → ∀ m ≤ s.length, M ≤ m →
          (Adm r (ctxAt fs s m) ∨ m = s.length) →
          (Adm r (ctxAt (ctxAt fs s M) (s.drop M) (m - M)) ∨ m - M = (s.drop M).length) ∧
          ctxAt (ctxAt fs s M) (s.drop M) (m - M) = ctxAt fs s m ∧ (s.drop M).drop (m - M) = s.drop m := by
        intro M _ m hm hMm ha
        have e1 : ctxAt (ctxAt fs s M) (s.drop M) (m - M) = ctxAt fs s m := by
          rw [ctxAt_drop, show M + (m - M) = m by omega]
        refine ⟨?_, e1, by rw [List.drop_drop, show M + (m - M) = m by omega]⟩
        rw [e1]; rcases ha with h | h
        · left; exact h
        · right; simp; omega
      constructor
      · constructor
        · intro h
          cases hr0 : mfM o r fs s with
          | Match =>
            rw [hIM]; exact ⟨0, by simp, starCond_zero o isRec fs s, by simpa [ctxAt] using (hM_r fs s admr0).mp hr0⟩
          | SubPatternDoesntMatch =>
            rw [hr0] at h; simp only [] at h
            obtain ⟨m, hm, hi⟩ := SC1 h
            rw [hIM]; exact ⟨m, hm.1, hm.2.2, hi⟩
          | EntirePatternDoesntMatch => rw [hr0] at h; cases h
        · intro h
          rw [hIM] at h
          obtain ⟨m, hm, hc, hi⟩ := h
          cases hr0 : mfM o r fs s with
          | Match => rfl
          | EntirePatternDoesntMatch =>
            exact absurd hi (hE_r fs s admr0 hr0 m hm (posAdm m hm hc))
          | SubPatternDoesntMatch =>
            simp only []
            have hnot0 : ¬ IM o r fs s := fun h' => by rw [(hM_r fs s admr0).mpr h'] at hr0; cases hr0
            cases hsc : scanM o isRec r fs s with
            | Match => rfl
            | SubPatternDoesntMatch =>
              exfalso
              rcases (starCond_iff_explored o isRec fs s m hm).mp hc with h0 | he
              · subst h0; exact hnot0 (by simpa [ctxAt] using hi)
              · exact SC2 hsc m he hi
            | EntirePatternDoesntMatch =>
              exfalso
              obtain ⟨M, hM1, hM2, hM3⟩ := SC3 hsc
              by_cases hmM : m < M
              · rcases (starCond_iff_explored o isRec fs s m hm).mp hc with h0 | he
                · subst h0; exact hnot0 (by simpa [ctxAt] using hi)
                · exact hM3 m hmM he hi
              · obtain ⟨a1, a2, a3⟩ := farAdm M hM1 m hm (by omega) (posAdm m hm hc)
                apply hE_r _ _ (explored_adm o isRec fs s M r hRec hM1) hM2 (m - M) (by simp; omega) a1
                rw [a2, a3]; exact hi
      · intro h k hk hadmk hik
        rw [hIM] at hik
        obtain ⟨m', hm', hc', hi'⟩ := hik
        have hm_le : k + m' ≤ s.length := by simp at hm'; omega
        have hi : IM o r (ctxAt fs s (k + m')) (s.drop (k + m')) := by
          rw [ctxAt_drop, List.drop_drop] at hi'; exact hi'
        have posAdm' : Adm r (ctxAt fs s (k + m')) ∨ k + m' = s.length := by
          by_cases hr : r.head? = some .anyRec
          · by_cases hm0 : m' = 0
            · subst hm0
              rcases hadmk with h1 | h1
              · left; intro _; simpa using h1 (hTrec (hRec hr))
              · right; simpa using h1
            · rcases hc'.2 (hRec hr) with h0 | h0 | h0
              · exact absurd h0 hm0
              · left; intro _
                rw [List.getElem?_drop] at h0
                simp [ctxAt, show k + m' ≠ 0 by omega, show k + m' - 1 = k + (m' - 1) by omega, h0]
              · right; simp at h0; omega
          · left; intro h'; exact absurd h' hr
        cases hr0 : mfM o r fs s with
        | Match => rw [hr0] at h; cases h
        | EntirePatternDoesntMatch =>
          exact hE_r fs s admr0 hr0 (k + m') hm_le posAdm' hi
        | SubPatternDoesntMatch =>
          rw [hr0] at h; simp only [] at h
          obtain ⟨M, hM1, hM2, hM3⟩ := SC3 h
          have hnot0 : ¬ IM o r fs s := fun h' => by rw [(hM_r fs s admr0).mpr h'] at hr0; cases hr0
          by_cases hmM : k + m' < M
          · by_cases h0 : k + m' = 0
            · have hk0 : k = 0 := by omega
              have hm0 : m' = 0 := by omega
              subst hk0; subst hm0
              exact hnot0 (by simpa [ctxAt] using hi)
            · apply hM3 (k + m') hmM _ hi
              refine (explored_inner o isRec fs s (k + m') (by omega)).mpr ⟨hm_le, ?_, fun hrr => ?_⟩
              · exact condM_take_mono o isRec fs s (k + m') M (by omega) hM1.2.2.1
              · by_cases hm0 : m' = 0
                · subst hm0
                  rcases hadmk with h2 | h2
                  · have hk1 : k ≠ 0 := by omega
                    have := h2 (hTrec hrr)
                    simp [ctxAt, hk1] at this
                    left; simpa using this
                  · right; simpa using h2
                · rcases hc'.2 hrr with h1 | h1 | h1
                  · exact absurd h1 hm0
                  · left
                    rw [List.getElem?_drop] at h1
                    rw [show k + m' - 1 = k + (m' - 1) by omega]; exact h1
                  · right; simp at h1; omega
          · obtain ⟨a1, a2, a3⟩ := farAdm M hM1 (k + m') hm_le (by omega) posAdm'
            apply hE_r _ _ (explored_adm o isRec fs s M r hRec hM1) hM2 (k + m' - M) (by simp; omega) a1
            rw [a2, a3]; exact hi

end GlobProofs
