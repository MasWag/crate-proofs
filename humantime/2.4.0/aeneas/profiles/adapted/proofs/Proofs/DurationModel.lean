import Spec
import Mathlib.Tactic

/-! Duration parser, model side: a release-shaped reading of the specification's
tokenizer (`tokenize`) in `releaseMode`, proved equal to it. Nothing here refers to
generated code; these are lemmas about `HumantimeSpec` definitions only. -/

namespace HumantimeProofs
open HumantimeSpec

abbrev RM : Mode := releaseMode

/-- Decimal value of a digit list (the model's fraction numerator). -/
def digval (ds : List Nat) : Nat := ds.foldl (fun a d => a * 10 + d) 0

theorem digval_append_one (ds : List Nat) (d : Nat) : digval (ds ++ [d]) = digval ds * 10 + d := by
  simp [digval, List.foldl_append]

theorem digval_lt (ds : List Nat) (h : ∀ d ∈ ds, d < 10) : digval ds < 10 ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp [digval]
  | append_singleton ds d ih =>
    rw [digval_append_one]
    have h1 := ih (fun x hx => h x (by simp [hx]))
    have h2 := h d (by simp)
    simp [pow_succ]
    nlinarith

/-! ### Character classes are disjoint -/

theorem isWS_of_digit {c : Nat} (h : isDigitC c = true) : isWS c = false := by
  simp only [isDigitC, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Bool.eq_false_iff]; intro h'
  simp only [isWS, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h'
  omega

theorem isUnit_of_digit {c : Nat} (h : isDigitC c = true) : isUnitC c = false := by
  simp only [isDigitC, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isUnitC, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq, beq_eq_false_iff_ne]
  omega

theorem isWS_of_unit {c : Nat} (h : isUnitC c = true) : isWS c = false := by
  simp only [isUnitC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [Bool.eq_false_iff]; intro h'
  simp only [isWS, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
    beq_iff_eq] at h'
  omega

theorem dot_classes : isDigitC 46 = false ∧ isWS 46 = false ∧ isUnitC 46 = false := by
  decide

theorem skipWs_cons_of_not_ws {c o : Nat} {r : Chars} (h : isWS c = false) :
    skipWs ((c, o) :: r) = (c, o) :: r := by
  simp [skipWs, h]

/-! ### Number scanning, release shape -/

/-- What the release's `scan_number_adapted` determines: the integer, the fraction
digits, and the remaining characters starting at the first unit character (or
empty). The first unit character is consumed by the release but kept here. -/
structure NumOut where
  n : Nat
  frac : Option (List Nat)
  r3 : Chars

def scanNumberM (len n : Nat) (cs : Chars) : Res DErr NumOut :=
  match scanInt RM n cs with
  | .err e => .err e
  | .ok (n', r1) =>
    match r1 with
    | [] => .ok ⟨n', none, []⟩
    | (c, o) :: r2 =>
      if isUnitC c then .ok ⟨n', none, (c, o) :: r2⟩
      else if c = 46 then
        match scanFracObs RM len o [] r2 with
        | .err e => .err e
        | .ok (ds, r3) => .ok ⟨n', some ds, r3⟩
      else .err (.invalidCharacter o)

theorem scanNumberM_nil (len n : Nat) : scanNumberM len n [] = .ok ⟨n, none, []⟩ := by
  simp [scanNumberM, scanInt]

theorem scanNumberM_digit (len n c o : Nat) (r : Chars) (h : isDigitC c = true) :
    scanNumberM len n ((c, o) :: r) =
      if n * 10 + (c - 48) > U64MAX then .err .numberOverflow
      else scanNumberM len (n * 10 + (c - 48)) r := by
  by_cases hov : n * 10 + (c - 48) > U64MAX
  · simp only [hov, ite_true]
    unfold scanNumberM; rw [scanInt]; simp [h, hov]
  · simp only [hov, ite_false]
    conv => lhs; unfold scanNumberM
    rw [scanInt]; simp only [h, hov, ite_true, ite_false]; rfl

theorem scanNumberM_ws (len n c o : Nat) (r : Chars) (h : isWS c = true) :
    scanNumberM len n ((c, o) :: r) = scanNumberM len n r := by
  have hd : isDigitC c = false := by
    cases hc : isDigitC c
    · rfl
    · rw [isWS_of_digit hc] at h; exact absurd h (by simp)
  unfold scanNumberM
  rw [scanInt]; simp [hd, h, RM, releaseMode]

theorem scanNumberM_other (len n c o : Nat) (r : Chars) (hd : isDigitC c = false)
    (hw : isWS c = false) :
    scanNumberM len n ((c, o) :: r) =
      if isUnitC c then .ok ⟨n, none, (c, o) :: r⟩
      else if c = 46 then
        match scanFracObs RM len o [] r with
        | .err e => .err e
        | .ok (ds, r3) => .ok ⟨n, some ds, r3⟩
      else .err (.invalidCharacter o) := by
  unfold scanNumberM
  rw [scanInt]; simp [hd, hw]

/-- `scanInt` in release mode stops at the end or at a character that is
neither a digit nor whitespace. -/
theorem scanInt_rm_stop (n : Nat) (cs : Chars) (n' : Nat) (r1 : Chars)
    (h : scanInt RM n cs = .ok (n', r1)) :
    r1.length ≤ cs.length ∧
    (∀ c o r, r1 = (c, o) :: r → isDigitC c = false ∧ isWS c = false) := by
  induction cs generalizing n with
  | nil => simp [scanInt] at h; obtain ⟨-, rfl⟩ := h; simp
  | cons hd tl ih =>
    obtain ⟨c, o⟩ := hd
    rw [scanInt] at h
    by_cases hdg : isDigitC c = true
    · simp only [hdg, ite_true] at h
      split at h
      · simp at h
      · have := ih _ h; exact ⟨by simp; omega, this.2⟩
    · simp only [hdg] at h
      by_cases hw : isWS c = true
      · simp [hw, RM, releaseMode] at h
        have := ih _ h; exact ⟨by simp; omega, this.2⟩
      · simp [hw] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨le_refl _, ?_⟩
        intro c' o' r' he
        simp at he; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        simp_all

/-- `scanFracObs` stops at the end or at a unit character. -/
theorem scanFracObs_stop (len pos : Nat) (acc : List Nat) (cs : Chars) (ds : List Nat) (r3 : Chars)
    (h : scanFracObs RM len pos acc cs = .ok (ds, r3)) :
    r3.length ≤ cs.length ∧ (∀ c o r, r3 = (c, o) :: r → isUnitC c = true) := by
  induction cs generalizing pos acc with
  | nil =>
    simp only [scanFracObs] at h
    split at h
    · simp at h
    · simp at h; obtain ⟨-, rfl⟩ := h; simp
  | cons hd tl ih =>
    obtain ⟨c, o⟩ := hd
    rw [scanFracObs] at h
    by_cases hdg : isDigitC c = true
    · simp only [hdg, ite_true] at h
      by_cases hlim : RM.fracDigitLimit = true ∧ acc.length + 1 ≥ 20
      · simp only [hlim, and_self, ite_true] at h; cases h
      · simp only [hlim, ite_false] at h
        have := ih _ _ h; exact ⟨by simp; omega, this.2⟩
    · simp only [hdg, Bool.false_eq_true, ite_false] at h
      by_cases hw : isWS c = true
      · simp only [hw, ite_true] at h
        have := ih _ _ h; exact ⟨by simp; omega, this.2⟩
      · simp only [hw, Bool.false_eq_true, ite_false] at h
        by_cases hu : isUnitC c = true
        · simp only [hu, ite_true] at h
          by_cases ha : acc = []
          · simp only [ha, ite_true] at h; cases h
          · simp only [ha, ite_false] at h
            cases h
            refine ⟨le_refl _, ?_⟩
            intro c' o' r' he; simp at he; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he; exact hu
        · simp only [hu, Bool.false_eq_true, ite_false] at h; cases h

theorem scanNumberM_stop (len n : Nat) (cs : Chars) (o : NumOut)
    (h : scanNumberM len n cs = .ok o) :
    o.r3.length ≤ cs.length ∧ (∀ c p r, o.r3 = (c, p) :: r → isUnitC c = true) := by
  unfold scanNumberM at h
  split at h
  · simp at h
  · rename_i n' r1 hsc
    obtain ⟨hl, _⟩ := scanInt_rm_stop _ _ _ _ hsc
    split at h
    · simp at h; subst h; simp
    · rename_i c p r2
      split_ifs at h with hu hdot
      · simp at h; subst h
        refine ⟨hl, ?_⟩
        intro c' p' r' he; simp at he; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he; exact hu
      · split at h
        · simp at h
        · rename_i ds r3 hf
          simp at h; subst h
          obtain ⟨hl2, hu2⟩ := scanFracObs_stop _ _ _ _ _ _ hf
          exact ⟨by simp at hl ⊢; omega, hu2⟩

/-! ### The tokenizer after the first digit of a span -/

/-- The body of `tokenize` after the first digit `n` of a span was read and `r`
remains (a verbatim copy of the corresponding part of `tokenize`). -/
def tokBody (m : Mode) (len fuel n : Nat) (r : Chars) : List Span × Option DErr :=
        match scanInt m n r with
        | .err e => ([], some e)
        | .ok (n, r1) =>
          let fr : Res DErr (Option (List Nat) × Chars) :=
            match r1 with
            | (46, dot) :: r2 =>
              if m.wsInNumber then
                match scanFracObs m len dot [] r2 with
                | .ok (ds, r3) => .ok (some ds, r3)
                | .err e => .err e
              else
                match scanFracDoc m dot r2 with
                | .ok (ds, r3) => .ok (some ds, r3)
                | .err e => .err e
            | _ => .ok (none, r1)
          match fr with
          | .err e => ([], some e)
          | .ok (frac, r3) =>
            match skipWs r3 with
            | [] => ([⟨n, frac, len, len, []⟩], none)
            | (c4, o4) :: r4 =>
              if isDigitC c4 then ([⟨n, frac, o4, o4, []⟩], none)
              else if !isUnitC c4 then ([], some (.invalidCharacter o4))
              else
                let word := ((c4, o4) :: r4).takeWhile (fun p => isUnitC p.1)
                let after := ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1)
                let sp (stop : Nat) : Span := ⟨n, frac, o4, stop, word.map (·.1)⟩
                match after with
                | [] => ([sp len], none)
                | (c5, o5) :: r5 =>
                  if isDigitC c5 then
                    let (sps, e) := tokenize m len fuel false o5 ((c5, o5) :: r5)
                    (sp o5 :: sps, e)
                  else if isWS c5 then
                    let (sps, e) := tokenize m len fuel false (offAt len r5) r5
                    (sp o5 :: sps, e)
                  else ([], some (.invalidCharacter o5))

theorem tokenize_digit (m : Mode) (len fuel : Nat) (first : Bool) (ss : Nat) (cs : Chars)
    (c o : Nat) (r : Chars) (h : skipWs cs = (c, o) :: r) (hc : isDigitC c = true) :
    tokenize m len (fuel + 1) first ss cs = tokBody m len fuel (c - 48) r := by
  rw [tokenize, h]
  simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem tokenize_empty (m : Mode) (len fuel : Nat) (ss : Nat) (cs : Chars)
    (h : skipWs cs = []) : tokenize m len fuel false ss cs = ([], none) := by
  cases fuel with
  | zero => simp [tokenize]
  | succ f => rw [tokenize, h]; simp

theorem tokenize_nonDigit (len fuel : Nat) (first : Bool) (ss : Nat) (cs : Chars)
    (c o : Nat) (r : Chars) (h : skipWs cs = (c, o) :: r) (hc : isDigitC c = false) :
    tokenize RM len (fuel + 1) first ss cs = ([], some (.numberExpected ss)) := by
  rw [tokenize, h]
  simp [hc, RM, releaseMode]

/-- The release-shaped form of `tokBody` in release mode. -/
def relBody (len fuel n : Nat) (r : Chars) : List Span × Option DErr :=
  match scanNumberM len n r with
  | .err e => ([], some e)
  | .ok o =>
    let word := (o.r3.takeWhile (fun p => isUnitC p.1)).map (·.1)
    let after := o.r3.dropWhile (fun p => isUnitC p.1)
    let sp (stop : Nat) : Span := ⟨o.n, o.frac, offAt len o.r3, stop, word⟩
    match after with
    | [] => ([sp len], none)
    | (c5, o5) :: r5 =>
      if isDigitC c5 then
        let (sps, e) := tokenize RM len fuel false o5 ((c5, o5) :: r5)
        (sp o5 :: sps, e)
      else if isWS c5 then
        let (sps, e) := tokenize RM len fuel false (offAt len r5) r5
        (sp o5 :: sps, e)
      else ([], some (.invalidCharacter o5))

/-- The fraction step of `tokBody` in release mode. -/
def frOf (len : Nat) (r1 : Chars) : Res DErr (Option (List Nat) × Chars) :=
            match r1 with
            | (46, dot) :: r2 =>
              if RM.wsInNumber then
                match scanFracObs RM len dot [] r2 with
                | .ok (ds, r3) => .ok (some ds, r3)
                | .err e => .err e
              else
                match scanFracDoc RM dot r2 with
                | .ok (ds, r3) => .ok (some ds, r3)
                | .err e => .err e
            | _ => .ok (none, r1)

/-- `tokBody` after the integer, with the fraction step named. -/
def tokTail (len fuel : Nat) (n : Nat) (fr : Res DErr (Option (List Nat) × Chars)) :
    List Span × Option DErr :=
          match fr with
          | .err e => ([], some e)
          | .ok (frac, r3) =>
            match skipWs r3 with
            | [] => ([⟨n, frac, len, len, []⟩], none)
            | (c4, o4) :: r4 =>
              if isDigitC c4 then ([⟨n, frac, o4, o4, []⟩], none)
              else if !isUnitC c4 then ([], some (.invalidCharacter o4))
              else
                let word := ((c4, o4) :: r4).takeWhile (fun p => isUnitC p.1)
                let after := ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1)
                let sp (stop : Nat) : Span := ⟨n, frac, o4, stop, word.map (·.1)⟩
                match after with
                | [] => ([sp len], none)
                | (c5, o5) :: r5 =>
                  if isDigitC c5 then
                    let (sps, e) := tokenize RM len fuel false o5 ((c5, o5) :: r5)
                    (sp o5 :: sps, e)
                  else if isWS c5 then
                    let (sps, e) := tokenize RM len fuel false (offAt len r5) r5
                    (sp o5 :: sps, e)
                  else ([], some (.invalidCharacter o5))

theorem tokBody_split (len fuel n : Nat) (r : Chars) :
    tokBody RM len fuel n r =
      match scanInt RM n r with
      | .err e => ([], some e)
      | .ok (n', r1) => tokTail len fuel n' (frOf len r1) := by
  unfold tokBody
  split <;> rfl

theorem frOf_dot (len dot : Nat) (r2 : Chars) :
    frOf len ((46, dot) :: r2) =
      match scanFracObs RM len dot [] r2 with
      | .ok (ds, r3) => .ok (some ds, r3)
      | .err e => .err e := rfl

theorem frOf_other (len c o : Nat) (r2 : Chars) (h : c ≠ 46) :
    frOf len ((c, o) :: r2) = .ok (none, (c, o) :: r2) := by
  unfold frOf
  split
  · rename_i heq; simp at heq; exact absurd heq.1.1 h
  · rfl

theorem tokTail_unit (len fuel n : Nat) (frac : Option (List Nat)) (c4 o4 : Nat) (r4 : Chars)
    (hu : isUnitC c4 = true) :
    tokTail len fuel n (.ok (frac, (c4, o4) :: r4)) =
      (let word := (((c4, o4) :: r4).takeWhile (fun p => isUnitC p.1)).map (·.1)
      let after := ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1)
      let sp (stop : Nat) : Span := ⟨n, frac, o4, stop, word⟩
      match after with
      | [] => ([sp len], none)
      | (c5, o5) :: r5 =>
        if isDigitC c5 then
          let (sps, e) := tokenize RM len fuel false o5 ((c5, o5) :: r5)
          (sp o5 :: sps, e)
        else if isWS c5 then
          let (sps, e) := tokenize RM len fuel false (offAt len r5) r5
          (sp o5 :: sps, e)
        else ([], some (.invalidCharacter o5))) := by
  have hd4 : isDigitC c4 = false := by
    cases hx : isDigitC c4
    · rfl
    · rw [isUnit_of_digit hx] at hu; exact absurd hu (by simp)
  simp only [tokTail, skipWs, isWS_of_unit hu, hd4, hu, Bool.false_eq_true, ite_false, Bool.not_true]

theorem tokBody_release (len fuel n : Nat) (r : Chars) :
    tokBody RM len fuel n r = relBody len fuel n r := by
  rw [tokBody_split]
  unfold relBody scanNumberM
  cases hsc : scanInt RM n r with
  | err e => rfl
  | ok v =>
    obtain ⟨n', r1⟩ := v
    obtain ⟨_, hstop⟩ := scanInt_rm_stop _ _ _ _ hsc
    simp only
    match r1, hstop with
    | [], _ => simp [frOf, tokTail, skipWs, offAt, List.takeWhile, List.dropWhile]
    | (c, o) :: r2, hstop =>
      obtain ⟨hd, hw⟩ := hstop c o r2 rfl
      by_cases hdot : c = 46
      · subst hdot
        have hu : isUnitC 46 = false := by decide
        rw [frOf_dot]
        simp only [hu, Bool.false_eq_true, ite_false, ite_true]
        cases hf : scanFracObs RM len o [] r2 with
        | err e => rfl
        | ok v2 =>
          obtain ⟨ds, r3⟩ := v2
          obtain ⟨_, hu3⟩ := scanFracObs_stop _ _ _ _ _ _ hf
          simp only
          match r3, hu3 with
          | [], _ => simp [tokTail, skipWs, offAt, List.takeWhile, List.dropWhile]
          | (c4, o4) :: r4, hu3 =>
            rw [tokTail_unit _ _ _ _ _ _ _ (hu3 c4 o4 r4 rfl)]
            rfl
      · rw [frOf_other _ _ _ _ hdot]
        simp only [hdot, ite_false]
        by_cases hu : isUnitC c = true
        · simp only [hu, ite_true]
          rw [tokTail_unit _ _ _ _ _ _ _ hu]
          rfl
        · simp only [hu, Bool.false_eq_true, ite_false]
          simp [tokTail, skipWs, hw, hd, hu]

/-! ### Combining spans and the tail error -/

def combine (bytes : List Nat) (acc : Nat) (t : List Span × Option DErr) : Option (Res DErr Nat) :=
  match evalSpans RM bytes acc t.1 with
  | some (.ok v) => some (match t.2 with | none => .ok v | some e => .err e)
  | r => r

theorem durationObs_eq (s : List Nat) :
    durationObs s =
      if s = [48] then some (.ok 0)
      else match decodeAt s 0 with
        | none => none
        | some cs => combine s 0 (tokenize RM s.length (cs.length + 1) true 0 cs) := by
  unfold durationObs durationModel combine
  by_cases h : s = [48]
  · simp [h]
  · simp only [h, ite_false]
    cases decodeAt s 0 with
    | none => rfl
    | some cs =>
      simp only
      cases tokenize releaseMode s.length (cs.length + 1) true 0 cs
      rfl

theorem combine_cons (bytes : List Nat) (acc : Nat) (sp : Span) (sps : List Span) (e : Option DErr) :
    combine bytes acc (sp :: sps, e) =
      match evalSpan RM acc sp bytes with
      | some (.ok acc') => combine bytes acc' (sps, e)
      | r => r := by
  unfold combine
  simp only [evalSpans]
  cases evalSpan RM acc sp bytes with
  | none => rfl
  | some r => cases r <;> rfl

theorem combine_nil_some (bytes : List Nat) (acc : Nat) (e : DErr) :
    combine bytes acc ([], some e) = some (.err e) := by
  simp [combine, evalSpans]

theorem combine_nil_none (bytes : List Nat) (acc : Nat) :
    combine bytes acc ([], none) = some (.ok acc) := by
  simp [combine, evalSpans]

/-! ### One step of `scanFracObs` in release mode -/

theorem frac_step_digit (len off c o : Nat) (acc : List Nat) (r : Chars) (h : isDigitC c = true) :
    scanFracObs RM len off acc ((c, o) :: r) =
      if acc.length + 1 ≥ 20 then .err .numberOverflow
      else scanFracObs RM len (offAt len r) ((c - 48) :: acc) r := by
  rw [scanFracObs]; simp [h, RM, releaseMode]

theorem frac_step_ws (len off c o : Nat) (acc : List Nat) (r : Chars) (h : isWS c = true) :
    scanFracObs RM len off acc ((c, o) :: r) = scanFracObs RM len (offAt len r) acc r := by
  have hd : isDigitC c = false := by
    cases hc : isDigitC c
    · rfl
    · rw [isWS_of_digit hc] at h; exact absurd h (by simp)
  rw [scanFracObs]; simp [h, hd]

theorem frac_step_unit (len off c o : Nat) (acc : List Nat) (r : Chars) (h : isUnitC c = true) :
    scanFracObs RM len off acc ((c, o) :: r) =
      if acc = [] then .err (.invalidCharacter off) else .ok (acc.reverse, (c, o) :: r) := by
  have hd : isDigitC c = false := by
    cases hc : isDigitC c
    · rfl
    · rw [isUnit_of_digit hc] at h; exact absurd h (by simp)
  rw [scanFracObs]; simp [h, hd, isWS_of_unit h]

theorem frac_step_other (len off c o : Nat) (acc : List Nat) (r : Chars) (hd : isDigitC c = false)
    (hw : isWS c = false) (hu : isUnitC c = false) :
    scanFracObs RM len off acc ((c, o) :: r) = .err (.invalidCharacter off) := by
  rw [scanFracObs]; simp [hd, hw, hu]

theorem pow10_succ_gt (k : Nat) (hk : k ≤ 19) : 10 ^ (k + 1) > U64MAX ↔ k + 1 ≥ 20 := by
  constructor
  · intro h; by_contra hc
    have : 10 ^ (k + 1) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [U64MAX] at h; omega
  · intro h; have : k = 19 := by omega
    subst this; simp [U64MAX]

end HumantimeProofs
