import Proofs.DurationModel

/-! Duration parser, model relations: under `¬ WsInNumber`, the release-mode model
(`durationObs`) agrees with the documented model wherever it does not report
`NumberOverflow` (soundness obligations of the specification). Model-only lemmas. -/

namespace HumantimeProofs
open HumantimeSpec

/-! ### The `¬ WsInNumber` premise, locally -/

def GC (prev : Option Nat) (cs : Chars) : Prop := wsInNumberAt (numberDots prev (cs.map (·.1))) = false

def updPrev (prev : Option Nat) (c : Nat) : Option Nat := if isWS c then prev else some c

theorem numberDots_cons (prev : Option Nat) (c : Nat) (rest : List Nat) :
    numberDots prev (c :: rest) =
      (if c == 46 && !(match prev with | some p => isDigitC p | none => false) then 0 else c) ::
        numberDots (updPrev prev c) rest := rfl

theorem GC_tail {prev : Option Nat} {c o : Nat} {r : Chars} (h : GC prev ((c, o) :: r)) :
    GC (updPrev prev c) r := by
  unfold GC at *
  simp only [List.map_cons, numberDots_cons, wsInNumberAt, Bool.or_eq_false_iff] at h
  exact h.2

theorem GC_append {prev : Option Nat} : ∀ (pre l : Chars), GC prev (pre ++ l) → ∃ p', GC p' l
  | [], l, h => ⟨prev, h⟩
  | (c, o) :: pre, l, h => by
    have := GC_tail (prev := prev) (c := c) (o := o) (r := pre ++ l) h
    exact GC_append (prev := updPrev prev c) pre l this

/-- Every suffix satisfies the local premise for some predecessor. -/
def AllG (cs : Chars) : Prop := ∀ l, l <:+ cs → ∃ prev, GC prev l

theorem AllG_suffix {cs l : Chars} (h : AllG cs) (hs : l <:+ cs) : AllG l :=
  fun l' hl' => h l' (hl'.trans hs)

theorem AllG_of_GC {prev : Option Nat} {cs : Chars} (h : GC prev cs) : AllG cs := by
  intro l ⟨pre, hpre⟩
  subst hpre
  exact GC_append pre l h

theorem skipWs_suffix (cs : Chars) : skipWs cs <:+ cs := by
  induction cs with
  | nil => exact List.suffix_refl _
  | cons hd tl ih =>
    obtain ⟨c, o⟩ := hd
    simp only [skipWs]; split
    · exact ih.trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

theorem skipWs_map (cs : Chars) : (skipWs cs).map (·.1) = (cs.map (·.1)).dropWhile isWS := by
  induction cs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨c, o⟩ := hd
    simp only [skipWs, List.map_cons, List.dropWhile_cons]
    split <;> simp_all

theorem isWS_46 : isWS 46 = false := by decide

theorem nd_dropWhile (p : Nat) (hp : isDigitC p = true) (L : List Nat) :
    (numberDots (some p) L).dropWhile isWS = numberDots (some p) (L.dropWhile isWS) := by
  induction L with
  | nil => rfl
  | cons c rest ih =>
    rw [numberDots_cons]
    by_cases hw : isWS c = true
    · have h46 : c ≠ 46 := by intro h; subst h; simp [isWS_46] at hw
      have : (if c == 46 && !(match some p with | some p => isDigitC p | none => false) then 0 else c) = c := by
        simp [h46]
      rw [this, List.dropWhile_cons, if_pos hw, List.dropWhile_cons, if_pos hw, updPrev, if_pos hw, ih]
    · rw [List.dropWhile_cons, List.dropWhile_cons, if_neg hw]
      have : (if c == 46 && !(match some p with | some p => isDigitC p | none => false) then 0 else c) = c := by
        simp [hp]
      rw [this, if_neg (by
        by_cases h46 : c = 46
        · subst h46; simp [isWS_46]
        · simpa using hw)]
      rw [numberDots_cons]
      simp [hp]

theorem nd_head (p : Nat) (hp : isDigitC p = true) (c : Nat) (rest : List Nat) :
    numberDots (some p) (c :: rest) = c :: numberDots (updPrev (some p) c) rest := by
  rw [numberDots_cons]; simp [hp]

/-- After a digit followed by whitespace, the next non-whitespace character is
neither a digit nor `.`. -/
def Hws (rest : Chars) : Prop :=
  ∀ w ow r', rest = (w, ow) :: r' → isWS w = true →
    ∀ c oc r'', skipWs rest = (c, oc) :: r'' → isDigitC c = false ∧ c ≠ 46

theorem wsAt_digit {x : Nat} {L : List Nat} (h : wsInNumberAt (x :: L) = false) (hx : isDigitC x = true)
    {w : Nat} {L' : List Nat} (hL : L = w :: L') (hw : isWS w = true) {c : Nat} {rest : List Nat}
    (hd : L.dropWhile isWS = c :: rest) : isDigitC c = false ∧ c ≠ 46 := by
  simp only [wsInNumberAt, Bool.or_eq_false_iff] at h
  obtain ⟨hh, -⟩ := h
  rw [hd] at hh; subst hL
  simp [hx, hw] at hh
  exact ⟨by cases h : isDigitC c <;> simp_all, by intro h; subst h; simp at hh⟩

theorem wsAt_dot {L : List Nat} (h : wsInNumberAt (46 :: L) = false) {w : Nat} {L' : List Nat}
    (hL : L = w :: L') : isWS w = false := by
  simp only [wsInNumberAt, Bool.or_eq_false_iff] at h
  obtain ⟨hh, -⟩ := h
  subst hL
  cases hw : isWS w
  · rfl
  · simp [hw] at hh

theorem nd_digit (prev : Option Nat) {d : Nat} (hd : isDigitC d = true) (L : List Nat) :
    numberDots prev (d :: L) = d :: numberDots (some d) L := by
  have hd46 : d ≠ 46 := by intro h; subst h; simp [isDigitC] at hd
  rw [numberDots_cons]; simp [hd46, updPrev, isWS_of_digit hd]

theorem nd_dot {p : Nat} (hp : isDigitC p = true) (L : List Nat) :
    numberDots (some p) (46 :: L) = 46 :: numberDots (some 46) L := by
  rw [numberDots_cons]; simp [hp, updPrev, isWS_46]

theorem nd_ws (prev : Option Nat) {w : Nat} (hw : isWS w = true) (L : List Nat) :
    numberDots prev (w :: L) = w :: numberDots prev L := by
  have hw46 : w ≠ 46 := by intro h; subst h; simp [isWS_46] at hw
  rw [numberDots_cons]; simp [hw46, updPrev, hw]

theorem F1 {prev : Option Nat} {d o : Nat} {rest : Chars} (h : GC prev ((d, o) :: rest))
    (hd : isDigitC d = true) : Hws rest := by
  intro w ow r' hr hw c oc r'' hs
  unfold GC at h
  rw [List.map_cons, nd_digit prev hd] at h
  subst hr
  have hm := congrArg (List.map (·.1)) hs
  rw [skipWs_map] at hm
  simp only [List.map_cons] at hm h
  refine wsAt_digit h hd (nd_ws _ hw _) hw (c := c) (rest := numberDots (updPrev (some d) c) (r''.map (·.1))) ?_
  rw [nd_dropWhile d hd, hm, nd_head d hd]

/-- A number dot (after a digit) is not followed by whitespace. -/
theorem F2 {p o : Nat} {rest : Chars} (h : GC (some p) ((46, o) :: rest)) (hp : isDigitC p = true) :
    ∀ w ow r', rest = (w, ow) :: r' → isWS w = false := by
  intro w ow r' hr
  subst hr
  unfold GC at h
  rw [List.map_cons, nd_dot hp] at h
  cases hw : isWS w
  · rfl
  · simp only [List.map_cons] at h
    have := wsAt_dot h (nd_ws _ hw _)
    rw [hw] at this; exact this

/-! ### Integer scan: release versus documented -/

theorem scanInt_mode (m : Mode) (hm : m.wsInNumber = false) (n : Nat) (r : Chars) :
    scanInt m n r = scanInt docMode n r := by
  induction r generalizing n with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨c, o⟩ := hd
    rw [scanInt, scanInt]
    simp only [hm, docMode, Bool.false_eq_true, false_and, ↓reduceIte, ih]

theorem scanInt_rm_ws (n : Nat) : ∀ (L : Chars), (∀ c o r', skipWs L = (c, o) :: r' → isDigitC c = false) →
    scanInt RM n L = .ok (n, skipWs L)
  | [], _ => rfl
  | (c, o) :: r, h => by
    by_cases hw : isWS c = true
    · have hd : isDigitC c = false := by
        cases hx : isDigitC c
        · rfl
        · rw [isWS_of_digit hx] at hw; exact absurd hw (by simp)
      rw [scanInt]; simp only [hd, hw, Bool.false_eq_true, ↓reduceIte, RM, releaseMode, and_self]
      have : skipWs ((c, o) :: r) = skipWs r := by simp [skipWs, hw]
      rw [this]; exact scanInt_rm_ws n r (by rw [← this]; exact h)
    · have hs : skipWs ((c, o) :: r) = (c, o) :: r := skipWs_cons_of_not_ws (by simpa using hw)
      have hd := h c o r hs
      rw [scanInt, hs]; simp [hd, hw]

theorem scan_int_sim : ∀ (r : Chars) (n p : Nat), GC (some p) r → isDigitC p = true → Hws r →
    (∀ e, scanInt docMode n r = .err e → scanInt RM n r = .err e) ∧
    (∀ n' r1, scanInt docMode n r = .ok (n', r1) → scanInt RM n r = .ok (n', skipWs r1) ∧
      ∃ p', isDigitC p' = true ∧ GC (some p') r1 ∧ Hws r1 ∧ r1 <:+ r ∧
        (∀ c o r', r1 = (c, o) :: r' → isDigitC c = false))
  | [], n, p, hG, hp, hH => by
    refine ⟨fun e h => by simp [scanInt] at h, fun n' r1 h => ?_⟩
    simp [scanInt] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, p, hp, hG, hH, List.suffix_refl _, fun c o r' h => by simp at h⟩
  | (c, o) :: rest, n, p, hG, hp, hH => by
    by_cases hd : isDigitC c = true
    · have hG' : GC (some c) rest := by
        have := GC_tail hG; simpa [updPrev, isWS_of_digit hd] using this
      have ih := scan_int_sim rest (n * 10 + (c - 48)) c hG' hd (F1 hG hd)
      by_cases hov : n * 10 + (c - 48) > U64MAX
      · refine ⟨fun e h => ?_, fun n' r1 h => ?_⟩
        · rw [scanInt] at h ⊢; simp only [hd, hov, ↓reduceIte] at h ⊢; exact h
        · rw [scanInt] at h; simp [hd, hov] at h
      · refine ⟨fun e h => ?_, fun n' r1 h => ?_⟩
        · rw [scanInt] at h ⊢; simp only [hd, hov, ↓reduceIte] at h ⊢; exact ih.1 e h
        · rw [scanInt] at h ⊢; simp only [hd, hov, ↓reduceIte] at h ⊢
          obtain ⟨h1, p', hp', hg, hh, hs, hnd⟩ := ih.2 n' r1 h
          exact ⟨h1, p', hp', hg, hh, hs.trans (List.suffix_cons _ _), hnd⟩
    · by_cases hw : isWS c = true
      · refine ⟨fun e h => ?_, fun n' r1 h => ?_⟩
        · rw [scanInt] at h; simp [hd, hw, docMode] at h
        · rw [scanInt] at h; simp [hd, hw, docMode] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨scanInt_rm_ws n _ (fun c' o' r' hs => (hH c o rest rfl hw c' o' r' hs).1), p, hp, hG, hH,
            List.suffix_refl _, fun c' o' r' h => by simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simpa using hd⟩
      · refine ⟨fun e h => ?_, fun n' r1 h => ?_⟩
        · rw [scanInt] at h; simp [hd, hw, docMode] at h
        · rw [scanInt] at h; simp [hd, hw, docMode] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, p, hp, hG, hH, List.suffix_refl _, fun c' o' r' h => ?_⟩
          · rw [scanInt, skipWs_cons_of_not_ws (by simpa using hw)]; simp [hd, hw]
          · simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simpa using hd

/-! ### Fraction scan: release versus documented -/

def FracSimRel (R : Res DErr (List Nat × Chars)) (ds : List Nat) (T : Chars) : Prop :=
  (R = .err .numberOverflow ∧ 20 ≤ ds.length) ∨ R = .ok (ds, skipWs T) ∨
  (∃ x ox rest, skipWs T = (x, ox) :: rest ∧ isUnitC x = false ∧ isDigitC x = false ∧
    R = .err (.invalidCharacter ox))

theorem frac_ws_run (len : Nat) : ∀ (L : Chars) (pos : Nat) (acc : List Nat), acc ≠ [] →
    pos = offAt len L → (∀ c o r', skipWs L = (c, o) :: r' → isDigitC c = false) →
    scanFracObs RM len pos acc L =
      match skipWs L with
      | [] => .ok (acc.reverse, [])
      | (x, ox) :: rest => if isUnitC x then .ok (acc.reverse, (x, ox) :: rest)
          else .err (.invalidCharacter ox)
  | [], pos, acc, ha, _, _ => by simp [scanFracObs, ha, skipWs]
  | (c, o) :: r, pos, acc, ha, hp, hs => by
    by_cases hw : isWS c = true
    · rw [frac_step_ws _ _ _ _ _ _ hw]
      have e : skipWs ((c, o) :: r) = skipWs r := by simp [skipWs, hw]
      rw [e]; exact frac_ws_run len r _ acc ha rfl (by rw [← e]; exact hs)
    · have e : skipWs ((c, o) :: r) = (c, o) :: r := skipWs_cons_of_not_ws (by simpa using hw)
      have hd := hs c o r e
      rw [e]
      by_cases hu : isUnitC c = true
      · rw [frac_step_unit _ _ _ _ _ _ hu]; simp [ha, hu]
      · rw [frac_step_other _ _ _ _ _ _ hd (by simpa using hw) (by simpa using hu)]
        simp [hu, hp, offAt]

theorem frac_sim (len : Nat) : ∀ (L : Chars) (pos : Nat) (acc : List Nat), (∃ prev, GC prev L) →
    (acc ≠ [] → pos = offAt len L) → (acc ≠ [] → Hws L) →
    (acc ≠ [] ∨ L.takeWhile (fun p => isDigitC p.1) ≠ []) →
    FracSimRel (scanFracObs RM len pos acc L)
      (acc.reverse ++ (L.takeWhile (fun p => isDigitC p.1)).map (·.1 - 48))
      (L.dropWhile (fun p => isDigitC p.1))
  | [], pos, acc, _, hpos, _, hne => by
    have ha : acc ≠ [] := by simpa using hne
    right; left; simp [scanFracObs, ha, skipWs]
  | (c, o) :: r, pos, acc, ⟨prev, hG⟩, hpos, hH, hne => by
    by_cases hd : isDigitC c = true
    · rw [frac_step_digit _ _ _ _ _ _ hd]
      split_ifs with hov
      · exact Or.inl ⟨rfl, by simp [List.takeWhile_cons, hd]; omega⟩
      · have ih := frac_sim len r (offAt len r) ((c - 48) :: acc) ⟨_, GC_tail hG⟩ (fun _ => rfl)
          (fun _ => F1 hG hd) (Or.inl (by simp))
        simp only [List.takeWhile_cons, hd, ↓reduceIte, List.dropWhile_cons, List.map_cons]
        simpa [List.reverse_cons, List.append_assoc] using ih
    · have ha : acc ≠ [] := by
        rcases hne with h | h
        · exact h
        · simp [List.takeWhile_cons, hd] at h
      simp only [List.takeWhile_cons, hd, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil,
        List.dropWhile_cons]
      have hsd : ∀ c' o' r', skipWs ((c, o) :: r) = (c', o') :: r' → isDigitC c' = false := by
        intro c' o' r' hs
        by_cases hw : isWS c = true
        · exact (hH ha c o r rfl hw c' o' r' hs).1
        · rw [skipWs_cons_of_not_ws (by simpa using hw)] at hs
          simp at hs; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs; simpa using hd
      simp only [FracSimRel]
      rw [frac_ws_run len _ pos acc ha (hpos ha) hsd]
      cases hs : skipWs ((c, o) :: r) with
      | nil => right; left; rfl
      | cons hd2 rest =>
        obtain ⟨x, ox⟩ := hd2
        by_cases hu : isUnitC x = true
        · right; left; simp [hu]
        · right; right
          exact ⟨x, ox, rest, rfl, by simpa using hu, hsd x ox rest hs, by simp [hu]⟩

theorem frac_nodigit (len dot : Nat) (L : Chars) (hD : L.takeWhile (fun p => isDigitC p.1) = [])
    (hw : ∀ w ow r', L = (w, ow) :: r' → isWS w = false) :
    scanFracObs RM len dot [] L = .err (.invalidCharacter dot) := by
  match L, hD, hw with
  | [], _, _ => simp [scanFracObs]
  | (c, o) :: r, hD, hw =>
    have hd : isDigitC c = false := by
      cases h : isDigitC c
      · rfl
      · simp [List.takeWhile_cons, h] at hD
    have hw' := hw c o r rfl
    by_cases hu : isUnitC c = true
    · rw [frac_step_unit _ _ _ _ _ _ hu]; simp
    · rw [frac_step_other _ _ _ _ _ _ hd hw' (by simpa using hu)]

/-! ### Tokenizer: release versus documented -/

/-- The fraction step of `tokBody` for any mode. -/
def frOfG (m : Mode) (len : Nat) (r1 : Chars) : Res DErr (Option (List Nat) × Chars) :=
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

/-- The tail of `tokBody` for any mode. -/
def tokTailG (m : Mode) (len fuel : Nat) (n : Nat) (fr : Res DErr (Option (List Nat) × Chars)) :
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
                    let (sps, e) := tokenize m len fuel false o5 ((c5, o5) :: r5)
                    (sp o5 :: sps, e)
                  else if isWS c5 then
                    let (sps, e) := tokenize m len fuel false (offAt len r5) r5
                    (sp o5 :: sps, e)
                  else ([], some (.invalidCharacter o5))

theorem tokBody_splitG (m : Mode) (len fuel n : Nat) (r : Chars) :
    tokBody m len fuel n r =
      match scanInt m n r with
      | .err e => ([], some e)
      | .ok (n', r1) => tokTailG m len fuel n' (frOfG m len r1) := by
  unfold tokBody
  cases scanInt m n r with
  | err e => rfl
  | ok v => obtain ⟨n', r1⟩ := v; rfl

theorem skipWs_idem (L : Chars) : skipWs (skipWs L) = skipWs L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨c, o⟩ := hd
    simp only [skipWs]; split
    · exact ih
    · simp [skipWs, *]

theorem tokTailG_skip (m : Mode) (len fuel n : Nat) (f : Option (List Nat)) (L : Chars) :
    tokTailG m len fuel n (.ok (f, L)) = tokTailG m len fuel n (.ok (f, skipWs L)) := by
  simp only [tokTailG, skipWs_idem]

theorem frOfG_other (m : Mode) (len : Nat) (L : Chars) (h : ∀ dot r2, L ≠ (46, dot) :: r2) :
    frOfG m len L = .ok (none, L) := by
  unfold frOfG
  split
  · rename_i dot r2; exact absurd rfl (h dot r2)
  · rfl

def TailRel (m : Mode) (eR eD : Option DErr) : Prop :=
  (eR = none ∧ eD = none) ∨ (∃ e e', eR = some e ∧ eD = some e' ∧ (m.neAtScanStart = true → e' = e))

def TokRel (m : Mode) (tR tD : List Span × Option DErr) : Prop :=
  ∃ X, tD.1 = tR.1 ++ X ∧
    ((tR.2 = some .numberOverflow ∧
        (tD.2 ≠ none ∨ ∃ sp ∈ X, ∃ ds, sp.frac = some ds ∧ 20 ≤ ds.length)) ∨
      (X = [] ∧ TailRel m tR.2 tD.2))

theorem TokRel_refl (m : Mode) (t : List Span × Option DErr) : TokRel m t t := by
  refine ⟨[], by simp, Or.inr ⟨rfl, ?_⟩⟩
  cases t.2 with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some e => exact Or.inr ⟨e, e, rfl, rfl, fun _ => rfl⟩

theorem TokRel_cons (m : Mode) (sp : Span) (tR tD : List Span × Option DErr) (h : TokRel m tR tD) :
    TokRel m (sp :: tR.1, tR.2) (sp :: tD.1, tD.2) := by
  obtain ⟨X, h1, h2⟩ := h
  exact ⟨X, by simp [h1], h2⟩

theorem TokRel_ovf (m : Mode) (tD : List Span × Option DErr)
    (h : tD.2 ≠ none ∨ ∃ sp ∈ tD.1, ∃ ds, sp.frac = some ds ∧ 20 ≤ ds.length) :
    TokRel m ([], some .numberOverflow) tD :=
  ⟨tD.1, by simp, Or.inl ⟨rfl, h⟩⟩

/-- A documented span tail after a fraction either reports an error or emits a span
carrying that fraction. -/
theorem tail_frac_mem (m : Mode) (len fuel n : Nat) (ds : List Nat) (T : Chars) :
    (tokTailG m len fuel n (.ok (some ds, T))).2 ≠ none ∨
      ∃ sp ∈ (tokTailG m len fuel n (.ok (some ds, T))).1, sp.frac = some ds := by
  simp only [tokTailG]
  cases skipWs T with
  | nil => right; simp
  | cons hd4 r4 =>
    obtain ⟨c4, o4⟩ := hd4
    dsimp only
    split_ifs
    · right; simp
    · left; simp
    · cases ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1) with
      | nil => right; simp
      | cons hd5 r5 =>
        obtain ⟨c5, o5⟩ := hd5
        dsimp only
        split_ifs
        · right; exact ⟨_, List.mem_cons_self .., rfl⟩
        · right; exact ⟨_, List.mem_cons_self .., rfl⟩
        · left; simp

theorem pair_cons_eq {α β : Type} (sp : α) (t : List α × β) :
    (match t with | (sps, e) => (sp :: sps, e)) = (sp :: t.1, t.2) := by
  cases t; rfl

theorem tail_sim (m : Mode) (len fuel n : Nat) (f : Option (List Nat))
    (ih : ∀ ss cs, AllG cs → TokRel m (tokenize RM len fuel false ss cs) (tokenize m len fuel false ss cs))
    (L : Chars) (hL : AllG L) :
    TokRel m (tokTailG RM len fuel n (.ok (f, L))) (tokTailG m len fuel n (.ok (f, L))) := by
  simp only [tokTailG]
  have hsL := skipWs_suffix L
  cases hs : skipWs L with
  | nil => exact TokRel_refl _ _
  | cons hd4 r4 =>
    obtain ⟨c4, o4⟩ := hd4
    dsimp only
    split_ifs
    · exact TokRel_refl _ _
    · exact TokRel_refl _ _
    · rw [hs] at hsL
      have hsa : ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1) <:+ (c4, o4) :: r4 :=
        List.dropWhile_suffix _
      cases ha : ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1) with
      | nil => exact TokRel_refl _ _
      | cons hd5 r5 =>
        obtain ⟨c5, o5⟩ := hd5
        rw [ha] at hsa
        dsimp only
        split_ifs
        · exact TokRel_cons _ _ _ _ (ih _ _ (AllG_suffix hL (hsa.trans hsL)))
        · exact TokRel_cons _ _ _ _ (ih _ _ (AllG_suffix hL
            (((List.suffix_cons _ _).trans hsa).trans hsL)))
        · exact TokRel_refl _ _

theorem tokenize_sim (m : Mode) (h1 : m.wsInNumber = false) (h3 : m.fracDigitLimit = false) (len : Nat) :
    ∀ fuel first ss cs, AllG cs →
      TokRel m (tokenize RM len fuel first ss cs) (tokenize m len fuel first ss cs)
  | 0, first, ss, cs, _ => by simp only [tokenize]; exact TokRel_refl _ _
  | fuel + 1, first, ss, cs, hA => by
    have ih : ∀ ss cs, AllG cs →
        TokRel m (tokenize RM len fuel false ss cs) (tokenize m len fuel false ss cs) :=
      fun ss cs hcs => tokenize_sim m h1 h3 len fuel false ss cs hcs
    have hsk := skipWs_suffix cs
    cases hs : skipWs cs with
    | nil =>
      rw [tokenize, tokenize, hs]
      exact TokRel_refl _ _
    | cons hd r =>
      obtain ⟨c, o⟩ := hd
      rw [hs] at hsk
      by_cases hdg : isDigitC c = true
      · rw [tokenize_digit _ _ _ _ _ _ _ _ _ hs hdg, tokenize_digit _ _ _ _ _ _ _ _ _ hs hdg,
          tokBody_splitG, tokBody_splitG, scanInt_mode m h1]
        obtain ⟨prev, hG⟩ := hA _ hsk
        have hG' : GC (some c) r := by
          have := GC_tail hG; simpa [updPrev, isWS_of_digit hdg] using this
        obtain ⟨SE, SO⟩ := scan_int_sim r (c - 48) c hG' hdg (F1 hG hdg)
        cases hdoc : scanInt docMode (c - 48) r with
        | err e => rw [SE e hdoc]; exact TokRel_refl _ _
        | ok v =>
          obtain ⟨n', r1⟩ := v
          obtain ⟨hrm, p', hp', hG1, hH1, hsuf, hnd⟩ := SO n' r1 hdoc
          rw [hrm]
          dsimp only
          have hA1 : AllG r1 := AllG_suffix hA ((hsuf.trans (List.suffix_cons _ _)).trans hsk)
          match r1, hG1, hH1, hnd, hA1 with
          | [], _, _, _, hA1 =>
            have e1 : frOfG m len [] = .ok (none, []) := rfl
            have e2 : frOfG RM len (skipWs []) = .ok (none, []) := rfl
            rw [e1, e2]
            exact tail_sim m len fuel n' none ih [] hA1
          | (c1, o1) :: r2, hG1, hH1, hnd, hA1 =>
            by_cases hdot : c1 = 46
            · subst hdot
              rw [skipWs_cons_of_not_ws isWS_46]
              have hw2 := F2 hG1 hp'
              have eR : frOfG RM len ((46, o1) :: r2) =
                  match scanFracObs RM len o1 [] r2 with
                  | .ok (ds, r3) => .ok (some ds, r3)
                  | .err e => .err e := rfl
              have eD : frOfG m len ((46, o1) :: r2) =
                  match scanFracDoc m o1 r2 with
                  | .ok (ds, r3) => .ok (some ds, r3)
                  | .err e => .err e := by
                simp only [frOfG, h1, Bool.false_eq_true, ↓reduceIte]
              rw [eR, eD]
              by_cases hD : r2.takeWhile (fun p => isDigitC p.1) = []
              · rw [frac_nodigit len o1 r2 hD hw2]
                have : scanFracDoc m o1 r2 = .err (.invalidCharacter o1) := by simp [scanFracDoc, hD]
                rw [this]; exact TokRel_refl _ _
              · have hfd : scanFracDoc m o1 r2 =
                    .ok ((r2.takeWhile (fun p => isDigitC p.1)).map (·.1 - 48),
                      r2.dropWhile (fun p => isDigitC p.1)) := by
                  simp [scanFracDoc, hD, h3]
                rw [hfd]
                dsimp only
                have hfr := frac_sim len r2 o1 [] ⟨_, GC_tail hG1⟩ (fun h => absurd rfl h)
                  (fun h => absurd rfl h) (Or.inr hD)
                simp only [List.reverse_nil, List.nil_append] at hfr
                have hAT : AllG (r2.dropWhile (fun p => isDigitC p.1)) :=
                  AllG_suffix hA1 ((List.dropWhile_suffix _).trans (List.suffix_cons _ _))
                rcases hfr with ⟨hr, h20⟩ | hr | ⟨x, ox, rest, hsx, hux, hdx, hr⟩
                · rw [hr]; dsimp only
                  apply TokRel_ovf
                  rcases tail_frac_mem m len fuel n' _ (r2.dropWhile (fun p => isDigitC p.1)) with h | ⟨sp, hsp, hf⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨sp, hsp, _, hf, h20⟩
                · rw [hr]; dsimp only
                  rw [tokTailG_skip m]
                  exact tail_sim m len fuel n' _ ih _ (AllG_suffix hAT (skipWs_suffix _))
                · rw [hr]; dsimp only
                  have : tokTailG m len fuel n' (.ok (some ((r2.takeWhile (fun p => isDigitC p.1)).map (·.1 - 48)),
                      r2.dropWhile (fun p => isDigitC p.1))) = ([], some (.invalidCharacter ox)) := by
                    simp only [tokTailG, hsx, hdx, hux, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                  rw [this]; exact TokRel_refl _ _
            · have hfr1 : frOfG m len ((c1, o1) :: r2) = .ok (none, (c1, o1) :: r2) :=
                frOfG_other _ _ _ (by intro dot r2' h; simp at h; exact hdot h.1.1)
              have hfr2 : frOfG RM len (skipWs ((c1, o1) :: r2)) = .ok (none, skipWs ((c1, o1) :: r2)) :=
                frOfG_other _ _ _ (by
                  intro dot r2' h
                  by_cases hw1 : isWS c1 = true
                  · exact (hH1 c1 o1 r2 rfl hw1 46 dot r2' h).2 rfl
                  · rw [skipWs_cons_of_not_ws (by simpa using hw1)] at h
                    simp at h; exact hdot h.1.1)
              rw [hfr1, hfr2, tokTailG_skip m]
              exact tail_sim m len fuel n' none ih _ (AllG_suffix hA1 (skipWs_suffix _))
      · rw [tokenize, tokenize, hs]
        simp only [hdg, Bool.not_false, ↓reduceIte, RM, releaseMode]
        exact ⟨[], by simp, Or.inr ⟨rfl, Or.inr ⟨_, _, rfl, rfl, fun h => by simp [h]⟩⟩⟩

/-! ### Evaluation: release versus documented -/

theorem addPart_rel (m : Mode) (h7 : m.nanosAccLimit = false) (h8 : m.panicAtBoundary = false)
    (acc a b : Nat) :
    (∀ x, addPart RM acc a b = some (.ok x) → addPart m acc a b = some (.ok x)) ∧
    (addPart RM acc a b = none → addPart m acc a b = some (.err .numberOverflow)) ∧
    (∀ e, addPart RM acc a b = some (.err e) → e = .numberOverflow) := by
  unfold addPart
  simp only [RM, releaseMode, h7, h8, true_and, Bool.false_eq_true, false_and, ↓reduceIte]
  refine ⟨fun x hx => ?_, fun hn => ?_, fun e he => ?_⟩ <;> split_ifs at * <;> simp_all

theorem evalSpan_rel (m : Mode) (h4 : m.nsFracOverflow = false) (h5 : m.fracMulLimit = false)
    (h6 : m.wholeSecFrac = false) (h7 : m.nanosAccLimit = false) (h8 : m.panicAtBoundary = false)
    (acc : Nat) (sp : Span) (bs : List Nat) :
    (∀ x, evalSpan RM acc sp bs = some (.ok x) → evalSpan m acc sp bs = some (.ok x)) ∧
    (∀ e, evalSpan RM acc sp bs = some (.err e) → e ≠ .numberOverflow → evalSpan m acc sp bs = some (.err e)) ∧
    (evalSpan RM acc sp bs = none → evalSpan m acc sp bs = some (.err .numberOverflow)) := by
  obtain ⟨n, frac, st, en, w⟩ := sp
  simp only [evalSpan]
  cases lookupUnit w with
  | none => simp
  | some u =>
    simp only
    by_cases hc : subSecond u = true ∧ n * scaleNs u > U64MAX
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      obtain ⟨A1, A2, A3⟩ := addPart_rel m h7 h8 acc (if subSecond u = true then 0 else n * scaleNs u / NS)
        (if subSecond u = true then n * scaleNs u else 0)
      cases hap : addPart RM acc (if subSecond u = true then 0 else n * scaleNs u / NS)
          (if subSecond u = true then n * scaleNs u else 0) with
      | none => rw [A2 hap]; simp
      | some r =>
        cases r with
        | err e => have := A3 e hap; subst this; simp
        | ok acc1 =>
          rw [A1 acc1 hap]; simp only
          cases frac with
          | none => simp
          | some ds =>
            simp only [RM, releaseMode, h4, h5, h6, true_and, Bool.false_eq_true, false_and, ↓reduceIte]
            split_ifs <;> first
              | (simp; done)
              | (obtain ⟨B1, B2, B3⟩ := addPart_rel m h7 h8 acc1 _ _
                 exact ⟨B1, fun e he hne => absurd (B3 e he) hne, B2⟩)

theorem evalSpans_rel (m : Mode) (h4 : m.nsFracOverflow = false) (h5 : m.fracMulLimit = false)
    (h6 : m.wholeSecFrac = false) (h7 : m.nanosAccLimit = false) (h8 : m.panicAtBoundary = false)
    (bs : List Nat) : ∀ (sps : List Span) (acc : Nat) (X : List Span),
    (∀ v, evalSpans RM bs acc sps = some (.ok v) → evalSpans m bs acc (sps ++ X) = evalSpans m bs v X) ∧
    (∀ e, evalSpans RM bs acc sps = some (.err e) → e ≠ .numberOverflow →
      evalSpans m bs acc (sps ++ X) = some (.err e)) ∧
    (evalSpans RM bs acc sps = none → evalSpans m bs acc (sps ++ X) = some (.err .numberOverflow))
  | [], acc, X => by simp [evalSpans]
  | sp :: sps, acc, X => by
    obtain ⟨E1, E2, E3⟩ := evalSpan_rel m h4 h5 h6 h7 h8 acc sp bs
    simp only [evalSpans, List.cons_append]
    cases hsp : evalSpan RM acc sp bs with
    | none => rw [E3 hsp]; simp
    | some r =>
      cases r with
      | err e =>
        refine ⟨fun v h => by simp at h, fun e' h hne => ?_, fun h => by simp at h⟩
        simp at h; subst h; rw [E2 e hsp hne]
      | ok a =>
        rw [E1 a hsp]
        exact evalSpans_rel m h4 h5 h6 h7 h8 bs sps a X

/-! ### Soundness obligations -/

def combineM (m : Mode) (bytes : List Nat) (acc : Nat) (t : List Span × Option DErr) : Option (Res DErr Nat) :=
  match evalSpans m bytes acc t.1 with
  | some (.ok v) => some (match t.2 with | none => .ok v | some e => .err e)
  | r => r

theorem durationModel_eq (m : Mode) (s : List Nat) :
    durationModel m s =
      if s = [48] then some (.ok 0)
      else match decodeAt s 0 with
        | none => none
        | some cs => combineM m s 0 (tokenize m s.length (cs.length + 1) true 0 cs) := by
  unfold durationModel combineM
  by_cases h : s = [48]
  · simp [h]
  · simp only [h, ite_false]
    cases decodeAt s 0 with
    | none => rfl
    | some cs =>
      simp only
      cases tokenize m s.length (cs.length + 1) true 0 cs
      rfl

/-- Core relation of the release and a documented mode on one input. -/
theorem combine_rel (m : Mode) (h4 : m.nsFracOverflow = false) (h5 : m.fracMulLimit = false)
    (h6 : m.wholeSecFrac = false) (h7 : m.nanosAccLimit = false) (h8 : m.panicAtBoundary = false)
    (bs : List Nat) (tR tD : List Span × Option DErr) (hT : TokRel m tR tD) :
    (∀ v, combineM RM bs 0 tR = some (.ok v) → combineM m bs 0 tD = some (.ok v)) ∧
    (∀ e, combineM RM bs 0 tR = some (.err e) → e ≠ .numberOverflow →
      ∃ e', combineM m bs 0 tD = some (.err e') ∧ (m.neAtScanStart = true → e' = e)) ∧
    (combineM RM bs 0 tR = none → combineM m bs 0 tD = some (.err .numberOverflow)) := by
  obtain ⟨sR, eR⟩ := tR
  obtain ⟨sD, eD⟩ := tD
  obtain ⟨X, hX, hrest⟩ := hT
  simp only at hX hrest
  subst hX
  have ES := evalSpans_rel m h4 h5 h6 h7 h8 bs sR 0 X
  obtain ⟨S1, S2, S3⟩ := ES
  unfold combineM
  simp only
  cases hev : evalSpans RM bs 0 sR with
  | none =>
    refine ⟨fun v h => by simp at h, fun e h => by simp at h, fun _ => ?_⟩
    rw [S3 hev]
  | some r =>
    cases r with
    | err e =>
      refine ⟨fun v h => by simp at h, fun e' h hne => ?_, fun h => by simp at h⟩
      simp at h; subst h
      exact ⟨e, by rw [S2 e hev hne], fun _ => rfl⟩
    | ok v =>
      have hv := S1 v hev
      rcases hrest with ⟨hov, -⟩ | ⟨rfl, htl⟩
      · subst hov
        refine ⟨fun v' h => by simp at h, fun e h hne => ?_, fun h => by simp at h⟩
        simp at h; exact absurd h.symm hne
      · simp only [List.append_nil] at hv ⊢
        rw [hv]
        simp only [evalSpans]
        rcases htl with ⟨rfl, rfl⟩ | ⟨e, e', rfl, rfl, hee⟩
        · exact ⟨fun v' h => h, fun e h => by simp at h, fun h => by simp at h⟩
        · refine ⟨fun v' h => by simp at h, fun e2 h hne => ?_, fun h => by simp at h⟩
          simp at h; subst h
          exact ⟨e', rfl, hee⟩

theorem obs_rel (m : Mode) (h1 : m.wsInNumber = false) (h3 : m.fracDigitLimit = false)
    (h4 : m.nsFracOverflow = false) (h5 : m.fracMulLimit = false)
    (h6 : m.wholeSecFrac = false) (h7 : m.nanosAccLimit = false) (h8 : m.panicAtBoundary = false)
    (s : List Nat) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s) :
    (∀ v, durationObs s = some (.ok v) → durationModel m s = some (.ok v)) ∧
    (∀ e, durationObs s = some (.err e) → e ≠ .numberOverflow →
      ∃ e', durationModel m s = some (.err e') ∧ (m.neAtScanStart = true → e' = e)) ∧
    (durationObs s = none → durationModel m s = some (.err .numberOverflow)) := by
  unfold ValidUtf8 at hu
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hu
  have hG : GC none cs := by
    unfold WsInNumber wsInNumber at hw
    rw [hcs] at hw
    simpa [GC] using hw
  have hT := tokenize_sim m h1 h3 s.length (cs.length + 1) true 0 cs (AllG_of_GC hG)
  obtain ⟨C1, C2, C3⟩ := combine_rel m h4 h5 h6 h7 h8 s _ _ hT
  have eo : durationObs s = durationModel RM s := rfl
  rw [eo, durationModel_eq, durationModel_eq]
  by_cases h48 : s = [48]
  · simp [h48]
  · simp only [h48, ↓reduceIte, hcs]
    exact ⟨C1, C2, C3⟩

theorem obs_ok_sound (s : List Nat) (v : Nat) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s) :
    durationObs s = some (.ok v) → durationDoc s = some (.ok v) :=
  (obs_rel docMode rfl rfl rfl rfl rfl rfl rfl s hu hw).1 v

theorem obs_err_sound (s : List Nat) (e : DErr) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s) :
    durationObs s = some (.err e) → e ≠ .numberOverflow → durationModel docModeNE s = some (.err e) := by
  intro h hne
  obtain ⟨e', h1, h2⟩ := (obs_rel docModeNE rfl rfl rfl rfl rfl rfl rfl s hu hw).2.1 e h hne
  rw [h1, h2 rfl]

/-- `obs_panic_doc` with the `¬ WsInNumber` premise of D3 (the obligation as written is
refuted, see `obs_panic_doc_refuted`). -/
theorem obs_panic_doc_ws (s : List Nat) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s) :
    durationObs s = none → durationDoc s = some (.err .numberOverflow) :=
  (obs_rel docMode rfl rfl rfl rfl rfl rfl rfl s hu hw).2.2

/-! ### Totality of the documented model -/

theorem addPart_doc (acc a b : Nat) :
    addPart docMode acc a b ≠ none ∧ ∀ x, addPart docMode acc a b = some (.ok x) → x ≤ DURMAX := by
  unfold addPart
  simp only [docMode, Bool.false_eq_true, false_and, ↓reduceIte]
  split_ifs with h <;> simp_all

theorem evalSpan_doc (acc : Nat) (sp : Span) (bs : List Nat) :
    evalSpan docMode acc sp bs ≠ none ∧ ∀ x, evalSpan docMode acc sp bs = some (.ok x) → x ≤ DURMAX := by
  obtain ⟨n, frac, st, en, w⟩ := sp
  simp only [evalSpan]
  cases lookupUnit w with
  | none => simp
  | some u =>
    simp only
    by_cases hc : subSecond u = true ∧ n * scaleNs u > U64MAX
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      obtain ⟨A1, A2⟩ := addPart_doc acc (if subSecond u = true then 0 else n * scaleNs u / NS)
        (if subSecond u = true then n * scaleNs u else 0)
      cases hap : addPart docMode acc (if subSecond u = true then 0 else n * scaleNs u / NS)
          (if subSecond u = true then n * scaleNs u else 0) with
      | none => exact absurd hap A1
      | some r =>
        cases r with
        | err e => simp
        | ok acc1 =>
          simp only
          cases frac with
          | none => simp only [Option.some.injEq, Res.ok.injEq]; exact ⟨by simp, fun x hx => hx ▸ A2 acc1 hap⟩
          | some ds =>
            simp only [docMode, Bool.false_eq_true, false_and, ↓reduceIte]
            split_ifs <;> first
              | (simp; done)
              | exact addPart_doc _ _ _

theorem evalSpans_doc (bs : List Nat) : ∀ (sps : List Span) (acc : Nat), acc ≤ DURMAX →
    evalSpans docMode bs acc sps ≠ none ∧ ∀ x, evalSpans docMode bs acc sps = some (.ok x) → x ≤ DURMAX
  | [], acc, h => by simp [evalSpans]; exact h
  | sp :: sps, acc, h => by
    obtain ⟨E1, E2⟩ := evalSpan_doc acc sp bs
    simp only [evalSpans]
    cases hsp : evalSpan docMode acc sp bs with
    | none => exact absurd hsp E1
    | some r =>
      cases r with
      | err e => simp
      | ok a => exact evalSpans_doc bs sps a (E2 a hsp)

theorem doc_total (s : List Nat) (hu : ValidUtf8 s) :
    ∃ r, durationDoc s = some r ∧ ∀ v, r = .ok v → v ≤ DURMAX := by
  unfold ValidUtf8 at hu
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hu
  have e : durationDoc s = durationModel docMode s := rfl
  rw [e, durationModel_eq]
  by_cases h48 : s = [48]
  · simp [h48]
  · simp only [h48, ↓reduceIte, hcs, combineM]
    obtain ⟨N, B⟩ := evalSpans_doc s (tokenize docMode s.length (cs.length + 1) true 0 cs).1 0 (by simp)
    cases hev : evalSpans docMode s 0 (tokenize docMode s.length (cs.length + 1) true 0 cs).1 with
    | none => exact absurd hev N
    | some r =>
      cases r with
      | err e => exact ⟨_, rfl, fun v h => by simp at h⟩
      | ok x =>
        cases (tokenize docMode s.length (cs.length + 1) true 0 cs).2 with
        | none => exact ⟨_, rfl, fun v h => by simp at h; subst h; exact B x hev⟩
        | some e => exact ⟨_, rfl, fun v h => by simp at h⟩

/-! ### Completeness on simple input -/

def FracDigits (sps : List Span) : Prop := ∀ sp ∈ sps, ∀ ds, sp.frac = some ds → ∀ d ∈ ds, d < 10

theorem tail_digits (len fuel n : Nat) (f : Option (List Nat)) (L : Chars)
    (hf : ∀ ds, f = some ds → ∀ d ∈ ds, d < 10)
    (ih : ∀ ss cs, FracDigits (tokenize docMode len fuel false ss cs).1) :
    FracDigits (tokTailG docMode len fuel n (.ok (f, L))).1 := by
  simp only [tokTailG]
  cases skipWs L with
  | nil => intro sp hsp ds hds; simp at hsp; subst hsp; exact hf ds hds
  | cons hd4 r4 =>
    obtain ⟨c4, o4⟩ := hd4
    dsimp only
    split_ifs
    · intro sp hsp ds hds; simp at hsp; subst hsp; exact hf ds hds
    · intro sp hsp; simp at hsp
    · cases ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1) with
      | nil => intro sp hsp ds hds; simp at hsp; subst hsp; exact hf ds hds
      | cons hd5 r5 =>
        obtain ⟨c5, o5⟩ := hd5
        dsimp only
        split_ifs
        · have hih := ih o5 ((c5, o5) :: r5)
          revert hih
          generalize tokenize docMode len fuel false o5 ((c5, o5) :: r5) = t
          intro hih
          obtain ⟨sps, e⟩ := t
          intro sp hsp ds hds
          simp only [List.mem_cons] at hsp
          rcases hsp with rfl | h
          · exact hf ds hds
          · exact hih sp h ds hds
        · have hih := ih (offAt len r5) r5
          revert hih
          generalize tokenize docMode len fuel false (offAt len r5) r5 = t
          intro hih
          obtain ⟨sps, e⟩ := t
          intro sp hsp ds hds
          simp only [List.mem_cons] at hsp
          rcases hsp with rfl | h
          · exact hf ds hds
          · exact hih sp h ds hds
        · intro sp hsp; simp at hsp

theorem mem_takeWhile_pred {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.takeWhile p → p x = true
  | [], x, h => by simp at h
  | a :: t, x, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i ha
      rcases List.mem_cons.mp h with rfl | h'
      · exact ha
      · exact mem_takeWhile_pred h'
    · simp at h

theorem foldl_eq_digval (ds : List Nat) : ds.foldl (fun a d => a * 10 + d) 0 = digval ds := rfl

theorem frOfG_doc_digits (len : Nat) (r1 : Chars) (f : Option (List Nat)) (T : Chars)
    (h : frOfG docMode len r1 = .ok (f, T)) : ∀ ds, f = some ds → ∀ d ∈ ds, d < 10 := by
  unfold frOfG at h
  split at h
  · simp only [docMode, Bool.false_eq_true, ↓reduceIte, scanFracDoc] at h
    split_ifs at h
    simp at h
    obtain ⟨rfl, -⟩ := h
    intro ds hds d hd
    simp at hds; subst hds
    simp only [List.mem_map] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    have := mem_takeWhile_pred hx
    simp [isDigitC] at this; omega
  · simp at h; obtain ⟨rfl, -⟩ := h; intro ds hds; simp at hds

theorem tokenize_doc_digits (len : Nat) :
    ∀ fuel first ss cs, FracDigits (tokenize docMode len fuel first ss cs).1
  | 0, _, _, _ => by simp [tokenize, FracDigits]
  | fuel + 1, first, ss, cs => by
    have ih := tokenize_doc_digits len fuel false
    cases hs : skipWs cs with
    | nil => rw [tokenize, hs]; intro sp hsp; simp at hsp
    | cons hd r =>
      obtain ⟨c, o⟩ := hd
      by_cases hdg : isDigitC c = true
      · rw [tokenize_digit _ _ _ _ _ _ _ _ _ hs hdg, tokBody_splitG]
        cases scanInt docMode (c - 48) r with
        | err e => intro sp hsp; simp at hsp
        | ok v =>
          obtain ⟨n', r1⟩ := v
          dsimp only
          cases hfr : frOfG docMode len r1 with
          | err e => intro sp hsp; simp [tokTailG] at hsp
          | ok v =>
            obtain ⟨f, T⟩ := v
            exact tail_digits len fuel n' f T (frOfG_doc_digits len r1 f T hfr) ih
      · rw [tokenize, hs]
        simp only [hdg, Bool.not_false, ↓reduceIte]
        intro sp hsp; simp at hsp

theorem addPart_complete (acc a b x : Nat) (h : addPart docMode acc a b = some (.ok x))
    (hb : acc % NS + b ≤ U64MAX) : addPart RM acc a b = some (.ok x) := by
  unfold addPart at h ⊢
  simp only [docMode, RM, releaseMode, true_and, Bool.false_eq_true, false_and, ↓reduceIte] at h ⊢
  rw [if_neg (by omega)]
  split_ifs at h ⊢ <;> simp_all

theorem simple_frac_bound (u : UnitK) (ds : List Nat) (hd : ∀ d ∈ ds, d < 10)
    (hl : ds.length ≤ (if u = .min then 8 else 9)) :
    digval ds * fracFactor u ≤ U64MAX ∧ digval ds < 10 ^ ds.length ∧
      fracFactor u ≤ 60 * NS ∧ (u = .min → 10 ^ ds.length ≤ 10 ^ 8) ∧ 10 ^ ds.length ≤ 10 ^ 9 := by
  have hlt := digval_lt ds hd
  have h9 : 10 ^ ds.length ≤ 10 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by split_ifs at hl <;> omega)
  refine ⟨?_, hlt, by cases u <;> simp [fracFactor, NS], ?_, h9⟩
  · cases u
    all_goals first
      | (simp only [fracFactor, U64MAX, NS]; omega)
      | (simp only [↓reduceIte] at hl
         have h8 : 10 ^ ds.length ≤ 10 ^ 8 := Nat.pow_le_pow_right (by norm_num) hl
         simp only [fracFactor, U64MAX, NS]; omega)
  · intro hu; subst hu; simp at hl; exact Nat.pow_le_pow_right (by norm_num) hl

theorem evalSpan_complete (acc : Nat) (sp : Span) (bs : List Nat) (hs : simpleSpan sp = true)
    (hd : ∀ ds, sp.frac = some ds → ∀ d ∈ ds, d < 10) (x : Nat)
    (h : evalSpan docMode acc sp bs = some (.ok x)) : evalSpan RM acc sp bs = some (.ok x) := by
  obtain ⟨n, frac, st, en, w⟩ := sp
  simp only [simpleSpan] at hs
  simp only at hd
  simp only [evalSpan] at h ⊢
  cases hl : lookupUnit w with
  | none => rw [hl] at h; simp at h
  | some u =>
    rw [hl] at h hs
    simp only at h hs ⊢
    have hm : acc % NS < NS := Nat.mod_lt _ (by simp [NS])
    simp only [Bool.and_eq_true] at hs
    obtain ⟨hsf, hsi⟩ := hs
    by_cases hc : subSecond u = true ∧ n * scaleNs u > U64MAX
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h ⊢
      cases hap : addPart docMode acc (if subSecond u = true then 0 else n * scaleNs u / NS)
          (if subSecond u = true then n * scaleNs u else 0) with
      | none => rw [hap] at h; simp at h
      | some r =>
        cases r with
        | err e => rw [hap] at h; simp at h
        | ok acc1 =>
          rw [hap] at h
          rw [addPart_complete _ _ _ _ hap (by
            split_ifs with hsub
            · simp only [hsub, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hsi
              simp [NS] at hm hsi ⊢; omega
            · simp [NS, U64MAX] at hm ⊢; omega)]
          simp only at h ⊢
          cases frac with
          | none => exact h
          | some ds =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hsf
            obtain ⟨⟨hlen, hns⟩, hwh⟩ := hsf
            have hm1 : acc1 % NS < NS := Nat.mod_lt _ (by simp [NS])
            obtain ⟨b1, b2, b3, b4, b5⟩ := simple_frac_bound u ds (hd ds rfl) hlen
            simp only [docMode, Bool.false_eq_true, false_and, ↓reduceIte, foldl_eq_digval] at h
            simp only [RM, releaseMode, true_and, foldl_eq_digval, hns, ↓reduceIte]
            rw [if_neg (by omega)]
            have hwh' : ¬ (wholeSecUnit u = true ∧
                (digval ds * (scaleNs u / NS)) % 10 ^ ds.length ≠ 0) := by
              rintro ⟨hw1, hw2⟩
              simp only [hw1, Bool.not_true, Bool.false_or, beq_iff_eq, foldl_eq_digval] at hwh
              exact hw2 hwh
            rw [if_neg hwh']
            change (if digval ds * scaleNs u % 10 ^ ds.length ≠ 0 then some (Res.err DErr.numberOverflow)
              else if wholeSecUnit u = true then
                addPart docMode acc1 (digval ds * scaleNs u / 10 ^ ds.length / NS)
                  (digval ds * scaleNs u / 10 ^ ds.length % NS)
              else addPart docMode acc1 0 (digval ds * scaleNs u / 10 ^ ds.length)) = some (.ok x) at h
            change (if digval ds * scaleNs u % 10 ^ ds.length ≠ 0 then some (Res.err DErr.numberOverflow)
              else if wholeSecUnit u = true then
                addPart RM acc1 (digval ds * scaleNs u / 10 ^ ds.length / NS)
                  (digval ds * scaleNs u / 10 ^ ds.length % NS)
              else addPart RM acc1 0 (digval ds * scaleNs u / 10 ^ ds.length)) = some (.ok x)
            split at h
            · simp at h
            rename_i hmod
            split
            · contradiction
            split at h
            · rename_i hwu
              split
              · exact addPart_complete acc1 _ _ x h
                  ((Nat.add_le_add hm1.le (Nat.mod_lt _ (by simp [NS] : 0 < NS)).le).trans (by decide))
              · contradiction
            · rename_i hwu
              split
              · contradiction
              refine addPart_complete acc1 0 (digval ds * scaleNs u / 10 ^ ds.length) x h ?_
              have hpos : 0 < 10 ^ ds.length := by positivity
              have hsc : scaleNs u ≤ 60 * NS := by
                clear * - hwu
                cases u <;> simp [scaleNs, wholeSecUnit, NS] at hwu ⊢
              have hv : digval ds * scaleNs u / 10 ^ ds.length < scaleNs u + 1 := by
                rw [Nat.div_lt_iff_lt_mul hpos]
                calc digval ds * scaleNs u < 10 ^ ds.length * (scaleNs u + 1) := by
                      have := Nat.mul_le_mul_right (scaleNs u) b2.le
                      rw [Nat.mul_add, Nat.mul_one]
                      exact Nat.lt_of_le_of_lt this (Nat.lt_add_of_pos_right hpos)
                  _ = (scaleNs u + 1) * 10 ^ ds.length := by ring
              exact (Nat.add_le_add hm1.le ((Nat.le_of_lt_succ hv).trans hsc)).trans (by decide)

theorem evalSpans_complete (bs : List Nat) : ∀ (sps : List Span) (acc v : Nat),
    (∀ sp ∈ sps, simpleSpan sp = true) → FracDigits sps →
    evalSpans docMode bs acc sps = some (.ok v) → evalSpans RM bs acc sps = some (.ok v)
  | [], acc, v, _, _, h => h
  | sp :: sps, acc, v, hs, hd, h => by
    simp only [evalSpans] at h ⊢
    cases hsp : evalSpan docMode acc sp bs with
    | none => rw [hsp] at h; simp at h
    | some r =>
      cases r with
      | err e => rw [hsp] at h; simp at h
      | ok a =>
        rw [hsp] at h
        rw [evalSpan_complete acc sp bs (hs sp (by simp)) (hd sp (by simp)) a hsp]
        exact evalSpans_complete bs sps a v (fun s h => hs s (by simp [h]))
          (fun s h => hd s (by simp [h])) h

theorem evalSpans_ok_lookup {m : Mode} {bs : List Nat} : ∀ (sps : List Span) (acc v : Nat),
    evalSpans m bs acc sps = some (.ok v) → ∀ sp ∈ sps, ∃ u, lookupUnit sp.word = some u
  | [], _, _, _ => by simp
  | sp :: sps, acc, v, h => by
    simp only [evalSpans] at h
    cases hsp : evalSpan m acc sp bs with
    | none => rw [hsp] at h; simp at h
    | some r =>
      cases r with
      | err e => rw [hsp] at h; simp at h
      | ok a =>
        rw [hsp] at h
        intro sp' hsp'
        rcases List.mem_cons.mp hsp' with rfl | h'
        · obtain ⟨n, frac, st, en, w⟩ := sp'
          simp only [evalSpan] at hsp
          cases hl : lookupUnit w with
          | none => rw [hl] at hsp; simp at hsp
          | some u => exact ⟨u, rfl⟩
        · exact evalSpans_ok_lookup sps a v h sp' h'

theorem obs_complete_simple (s : List Nat) (v : Nat) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s)
    (hs : SimpleSpans s) : durationDoc s = some (.ok v) → durationObs s = some (.ok v) := by
  intro hdoc
  unfold ValidUtf8 at hu
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hu
  have hG : GC none cs := by
    unfold WsInNumber wsInNumber at hw
    rw [hcs] at hw
    simpa [GC] using hw
  have hsimple : ∀ sp ∈ (tokenize docMode s.length (cs.length + 1) true 0 cs).1, simpleSpan sp = true := by
    unfold SimpleSpans simpleSpans at hs
    rw [hcs] at hs
    simpa [List.all_eq_true] using hs
  have hdig := tokenize_doc_digits s.length (cs.length + 1) true 0 cs
  have hT := tokenize_sim docMode rfl rfl s.length (cs.length + 1) true 0 cs (AllG_of_GC hG)
  have eo : durationObs s = durationModel RM s := rfl
  have ed : durationDoc s = durationModel docMode s := rfl
  rw [ed, durationModel_eq] at hdoc
  rw [eo, durationModel_eq]
  by_cases h48 : s = [48]
  · simp [h48] at hdoc ⊢; exact hdoc
  · simp only [h48, ↓reduceIte, hcs] at hdoc ⊢
    generalize tokenize docMode s.length (cs.length + 1) true 0 cs = tD at hT hsimple hdig hdoc
    generalize tokenize RM s.length (cs.length + 1) true 0 cs = tR at hT
    obtain ⟨sD, eD⟩ := tD
    obtain ⟨sR, eR⟩ := tR
    obtain ⟨X, hX, hrest⟩ := hT
    simp only at hX hrest hsimple hdig
    unfold combineM at hdoc ⊢
    simp only at hdoc ⊢
    cases hev : evalSpans docMode s 0 sD with
    | none => rw [hev] at hdoc; simp at hdoc
    | some r =>
      cases r with
      | err e => rw [hev] at hdoc; simp at hdoc
      | ok w =>
        rw [hev] at hdoc
        have heD : eD = none := by cases eD <;> simp_all
        subst heD
        simp at hdoc; subst hdoc
        rcases hrest with ⟨-, hne | ⟨sp, hsp, ds, hfr, h20⟩⟩ | ⟨rfl, htl⟩
        · exact absurd rfl hne
        · exfalso
          have hspD : sp ∈ sD := by rw [hX]; exact List.mem_append_right _ hsp
          obtain ⟨u, hu⟩ := evalSpans_ok_lookup sD 0 _ hev sp hspD
          have hss := hsimple sp hspD
          obtain ⟨n, frac, st, en, w⟩ := sp
          simp only at hfr hu; subst hfr
          simp only [simpleSpan, hu, Bool.and_eq_true, decide_eq_true_eq] at hss
          have := hss.1.1.1
          split_ifs at this <;> omega
        · simp only [List.append_nil] at hX
          subst hX
          have heR : eR = none := by
            rcases htl with ⟨h1, -⟩ | ⟨e, e', -, h2, -⟩
            · exact h1
            · cases h2
          subst heR
          rw [evalSpans_complete s sD 0 _ hsimple hdig hev]

/-! ### `NumberExpected` offsets of the documented model -/

def NotNE (e : DErr) : Prop := ∀ o, e ≠ .numberExpected o

theorem addPart_err_ovf (m : Mode) (acc a b : Nat) (e : DErr) (h : addPart m acc a b = some (.err e)) :
    e = .numberOverflow := by
  unfold addPart at h; simp only at h; split_ifs at h <;> simp_all

theorem evalSpan_notNE (m : Mode) (acc : Nat) (sp : Span) (bs : List Nat) (e : DErr)
    (h : evalSpan m acc sp bs = some (.err e)) : NotNE e := by
  intro o ho; subst ho
  obtain ⟨n, frac, st, en, w⟩ := sp
  simp only [evalSpan] at h
  cases hl : lookupUnit w with
  | none => rw [hl] at h; simp at h
  | some u =>
    rw [hl] at h; simp only at h
    by_cases h1 : subSecond u = true ∧ n * scaleNs u > U64MAX
    · simp [h1] at h
    · simp only [h1, ↓reduceIte] at h
      cases hap : addPart m acc (if subSecond u = true then 0 else n * scaleNs u / NS)
          (if subSecond u = true then n * scaleNs u else 0) with
      | none => rw [hap] at h; simp at h
      | some r =>
        cases r with
        | err e' =>
          rw [hap] at h; simp at h; subst h
          have := addPart_err_ovf _ _ _ _ _ hap; cases this
        | ok acc1 =>
          rw [hap] at h; simp only at h
          cases frac with
          | none => simp at h
          | some ds =>
            simp only at h
            split_ifs at h <;> first
              | (simp at h; done)
              | (have := addPart_err_ovf _ _ _ _ _ h; cases this)

theorem evalSpans_notNE (m : Mode) (bs : List Nat) : ∀ (sps : List Span) (acc : Nat) (e : DErr),
    evalSpans m bs acc sps = some (.err e) → NotNE e
  | [], acc, e, h => by simp [evalSpans] at h
  | sp :: sps, acc, e, h => by
    simp only [evalSpans] at h
    cases hsp : evalSpan m acc sp bs with
    | none => rw [hsp] at h; simp at h
    | some r =>
      cases r with
      | err e' => rw [hsp] at h; simp at h; subst h; exact evalSpan_notNE m acc sp bs _ hsp
      | ok a => rw [hsp] at h; exact evalSpans_notNE m bs sps a e h

theorem scanInt_doc_suffix (n : Nat) : ∀ (r : Chars) (n' : Nat) (r1 : Chars),
    scanInt docMode n r = .ok (n', r1) → r1 <:+ r
  | [], n', r1, h => by simp [scanInt] at h; rw [← h.2]
  | (c, o) :: rest, n', r1, h => by
    rw [scanInt] at h
    by_cases hd : isDigitC c = true
    · simp only [hd, ↓reduceIte] at h
      split at h
      · simp at h
      · exact (scanInt_doc_suffix _ rest n' r1 h).trans (List.suffix_cons _ _)
    · simp [hd, docMode] at h; rw [← h.2]

theorem scanInt_err_ovf (m : Mode) (n : Nat) : ∀ (r : Chars) (e : DErr),
    scanInt m n r = .err e → e = .numberOverflow
  | [], e, h => by simp [scanInt] at h
  | (c, o) :: rest, e, h => by
    rw [scanInt] at h
    by_cases hd : isDigitC c = true
    · simp only [hd, ↓reduceIte] at h
      split at h
      · simp at h; exact h.symm
      · exact scanInt_err_ovf m _ rest e h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · exact scanInt_err_ovf m _ rest e h
      · simp at h

theorem frOfG_doc (len : Nat) (r1 : Chars) :
    (∀ f T, frOfG docMode len r1 = .ok (f, T) → T <:+ r1) ∧
    (∀ e, frOfG docMode len r1 = .err e → NotNE e) := by
  unfold frOfG
  split
  · rename_i dot r2
    simp only [docMode, Bool.false_eq_true, ↓reduceIte, scanFracDoc, false_and]
    split_ifs
    · exact ⟨fun f T h => by simp at h, fun e h => by intro o ho; subst ho; simp at h⟩
    · refine ⟨fun f T h => ?_, fun e h => by simp at h⟩
      simp at h; rw [← h.2]
      exact (List.dropWhile_suffix _).trans (List.suffix_cons _ _)
  · exact ⟨fun f T h => by simp at h; rw [← h.2], fun e h => by simp at h⟩

theorem skipWs_head {cs : Chars} {c o : Nat} {r : Chars} (h : skipWs cs = (c, o) :: r) : isWS c = false := by
  induction cs with
  | nil => simp [skipWs] at h
  | cons hd tl ih =>
    obtain ⟨c', o'⟩ := hd
    simp only [skipWs] at h
    split at h
    · exact ih h
    · rename_i hw; simp at h; obtain ⟨⟨rfl, rfl⟩, -⟩ := h; simpa using hw

def NEsrc (cs : Chars) (o : Nat) : Prop := ∃ c, (c, o) ∈ cs ∧ isWS c = false ∧ isDigitC c = false

theorem NEsrc_suffix {l cs : Chars} {o : Nat} (hs : l <:+ cs) (h : NEsrc l o) : NEsrc cs o := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact ⟨c, hs.subset hc, h1, h2⟩

theorem tail_ne (len fuel n : Nat) (f : Option (List Nat)) (T : Chars)
    (ih : ∀ ss cs o, (tokenize docMode len fuel false ss cs).2 = some (.numberExpected o) → NEsrc cs o)
    (o : Nat) (h : (tokTailG docMode len fuel n (.ok (f, T))).2 = some (.numberExpected o)) :
    NEsrc T o := by
  simp only [tokTailG] at h
  have hsT := skipWs_suffix T
  cases hs : skipWs T with
  | nil => rw [hs] at h; simp at h
  | cons hd4 r4 =>
    obtain ⟨c4, o4⟩ := hd4
    rw [hs] at h hsT
    dsimp only at h
    have hsa : ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1) <:+ (c4, o4) :: r4 :=
      List.dropWhile_suffix _
    split at h
    · simp at h
    split at h
    · simp at h
    · cases ha : ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1) with
      | nil => rw [ha] at h; simp at h
      | cons hd5 r5 =>
        obtain ⟨c5, o5⟩ := hd5
        rw [ha] at h hsa
        dsimp only at h
        split at h
        · have := ih o5 ((c5, o5) :: r5) o
          revert h this
          generalize tokenize docMode len fuel false o5 ((c5, o5) :: r5) = t
          obtain ⟨sps, e⟩ := t
          intro h this
          exact NEsrc_suffix (hsa.trans hsT) (this h)
        split at h
        · have := ih (offAt len r5) r5 o
          revert h this
          generalize tokenize docMode len fuel false (offAt len r5) r5 = t
          obtain ⟨sps, e⟩ := t
          intro h this
          exact NEsrc_suffix (((List.suffix_cons _ _).trans hsa).trans hsT) (this h)
        · simp at h

theorem tokenize_ne (len : Nat) : ∀ fuel first ss cs o,
    (tokenize docMode len fuel first ss cs).2 = some (.numberExpected o) → NEsrc cs o
  | 0, _, _, _, o, h => by simp [tokenize] at h
  | fuel + 1, first, ss, cs, o, h => by
    have ih := tokenize_ne len fuel false
    have hsk := skipWs_suffix cs
    cases hs : skipWs cs with
    | nil => rw [tokenize, hs] at h; split_ifs at h <;> simp at h
    | cons hd r =>
      obtain ⟨c, o'⟩ := hd
      rw [hs] at hsk
      by_cases hdg : isDigitC c = true
      · rw [tokenize_digit _ _ _ _ _ _ _ _ _ hs hdg, tokBody_splitG] at h
        cases hsc : scanInt docMode (c - 48) r with
        | err e =>
          rw [hsc] at h; simp at h; subst h
          have := scanInt_err_ovf _ _ _ _ hsc; cases this
        | ok v =>
          obtain ⟨n', r1⟩ := v
          rw [hsc] at h; dsimp only at h
          have hr1 := scanInt_doc_suffix _ _ _ _ hsc
          obtain ⟨F1', F2'⟩ := frOfG_doc len r1
          cases hfr : frOfG docMode len r1 with
          | err e =>
            rw [hfr] at h; simp [tokTailG] at h; subst h
            exact absurd rfl (F2' _ hfr o)
          | ok v =>
            obtain ⟨f, T⟩ := v
            rw [hfr] at h
            have := tail_ne len fuel n' f T ih o h
            exact NEsrc_suffix ((((F1' f T hfr).trans hr1).trans (List.suffix_cons _ _)).trans hsk) this
      · rw [tokenize, hs] at h
        simp [hdg, docMode] at h; subst h
        exact NEsrc_suffix hsk ⟨c, by simp, skipWs_head hs, by simpa using hdg⟩

theorem ne_offset_doc (s : List Nat) (o : Nat) (hu : ValidUtf8 s) :
    durationDoc s = some (.err (.numberExpected o)) →
    ∃ c, (c, o) ∈ (decodeAt s 0).getD [] ∧ isWS c = false ∧ isDigitC c = false := by
  intro h
  unfold ValidUtf8 at hu
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hu
  have ed : durationDoc s = durationModel docMode s := rfl
  rw [ed, durationModel_eq] at h
  rw [hcs]
  by_cases h48 : s = [48]
  · simp [h48] at h
  · simp only [h48, ↓reduceIte, hcs, combineM] at h
    generalize ht : tokenize docMode s.length (cs.length + 1) true 0 cs = t at h
    obtain ⟨sps, e⟩ := t
    simp only at h
    cases hev : evalSpans docMode s 0 sps with
    | none => rw [hev] at h; simp at h
    | some r =>
      cases r with
      | err e' =>
        rw [hev] at h; simp at h; subst h
        exact absurd rfl (evalSpans_notNE docMode s sps 0 _ hev o)
      | ok v =>
        rw [hev] at h
        cases e with
        | none => simp at h
        | some e =>
          simp at h; subst h
          have := tokenize_ne s.length (cs.length + 1) true 0 cs o (by rw [ht])
          exact this

end HumantimeProofs
