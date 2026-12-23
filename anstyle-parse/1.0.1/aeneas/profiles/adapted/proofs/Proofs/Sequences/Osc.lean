import Proofs.Advance

/-!
# Sequence contracts (adapted profile): shared lemmas and `Osc_sequence_spec`

`splitBy` lemmas, one-step corollaries of `advance_step` for steps that make at most one
call, the table entries used by escape sequences, and the proof of `Osc_sequence_spec`.
-/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace AnstyleParseAdaptedProofs

/-! ## `splitBy` -/

theorem splitBy_ne_nil (s : Nat) (l : List Nat) : splitBy s l ≠ [] := by
  cases l with
  | nil => simp [splitBy]
  | cons x xs =>
    simp only [splitBy]
    split
    · simp
    · split <;> simp

/-- Append a value to the last list (creating one if there is none). -/
def appLast : List (List Nat) → Nat → List (List Nat)
  | [], c => [[c]]
  | [g], c => [g ++ [c]]
  | g :: gs, c => g :: appLast gs c

theorem appLast_snoc (A : List (List Nat)) (g : List Nat) (c : Nat) :
    appLast (A ++ [g]) c = A ++ [g ++ [c]] := by
  induction A with
  | nil => simp [appLast]
  | cons a A ih =>
    cases A with
    | nil => simp [appLast]
    | cons a' A' => simp only [List.cons_append] at ih ⊢; rw [appLast, ih]; simp

theorem splitBy_snoc (s : Nat) (q : List Nat) (c : Nat) :
    splitBy s (q ++ [c]) = if c = s then splitBy s q ++ [[]] else appLast (splitBy s q) c := by
  induction q with
  | nil => by_cases h : c = s <;> simp [splitBy, h, appLast]
  | cons x q ih =>
    simp only [List.cons_append, splitBy, ih]
    have hne := splitBy_ne_nil s q
    generalize splitBy s q = R at hne ⊢
    obtain ⟨g, gs, rfl⟩ : ∃ g gs, R = g :: gs := by
      cases R with
      | nil => exact absurd rfl hne
      | cons g gs => exact ⟨g, gs, rfl⟩
    by_cases hx : x = s <;> by_cases hc : c = s <;> simp only [hx, hc, ite_true, ite_false]
    · rfl
    · cases gs <;> rfl
    · rfl
    · cases gs <;> rfl

theorem splitBy_snoc' (s : Nat) (q : List Nat) (c : Nat) (Qi : List (List Nat)) (ql : List Nat)
    (h : splitBy s q = Qi ++ [ql]) :
    splitBy s (q ++ [c]) = if c = s then Qi ++ [ql] ++ [[]] else Qi ++ [ql ++ [c]] := by
  rw [splitBy_snoc, h, appLast_snoc]

theorem splitBy_nosep (s : Nat) (U : List Nat) (hU : s ∉ U) : splitBy s U = [U] := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    have hx : x ≠ s := fun h => hU (h ▸ List.mem_cons_self)
    have : s ∉ U := fun h => hU (List.mem_cons_of_mem _ h)
    simp only [splitBy, ih this, hx, ite_false]

theorem splitBy_sep (s : Nat) (U r : List Nat) (hU : s ∉ U) :
    splitBy s (U ++ s :: r) = U :: splitBy s r := by
  induction U with
  | nil => simp [splitBy]
  | cons x U ih =>
    have hx : x ≠ s := fun h => hU (h ▸ List.mem_cons_self)
    have : s ∉ U := fun h => hU (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, splitBy, ih this, hx, ite_false]

/-! ## One step without accumulator, `Print` or `OscPut` concerns -/

theorem allMatch_nil (cs : List ActualCall) (h : AllMatch cs []) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons _ _ => exact absurd h (by simp [AllMatch])

theorem allMatch_single (cs : List ActualCall) (c : Call) (h : AllMatch cs [c]) :
    ∃ a, cs = [a] ∧ a.Matches c := by
  cases cs with
  | nil => exact absurd h (by simp [AllMatch])
  | cons a rest =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨a, by rw [allMatch_nil rest h2], h1⟩

section
variable {C P K : Type} (acc : CharAccumulator C) (perf : Perform P) (bc : ByteCharAdapted K)

theorem step_gen (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (habs : Abs p m)
    (hu : m.state ≠ .Utf8) (hb : (specTransition m.state b.val).2 ≠ .BeginUtf8)
    (hp : (specTransition m.state b.val).2 ≠ .Print)
    (hraw : (specTransition m.state b.val).2 = .OscPut → p.osc_raw.val.length < Usize.max) :
    ∃ cs p', AllMatch cs (specPureRelease m b.val none).1 ∧
      Abs p' (specPureRelease m b.val none).2 ∧
      Parser.advance_adapted acc perf bc p x b = (do
        let y ← replay perf x cs
        ok (p', y)) := by
  obtain ⟨F, hF, hres⟩ := advance_step acc perf bc p m x b habs (fun _ h => absurd h hp)
    (fun _ h => hraw h)
  have hn : needsAdd m b.val = false := by simp [needsAdd_eq m b.val hu, hb]
  have ha := addStep_none acc m b hn
  obtain ⟨h1, h2⟩ := hF none ha
  exact ⟨(F none).1, (F none).2, h1, h2, by rw [hres, ha]; simp only [bind_tc_ok, bind_ok]⟩

theorem step_silent (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (habs : Abs p m)
    (hu : m.state ≠ .Utf8) (hb : (specTransition m.state b.val).2 ≠ .BeginUtf8)
    (hp : (specTransition m.state b.val).2 ≠ .Print)
    (hraw : (specTransition m.state b.val).2 = .OscPut → p.osc_raw.val.length < Usize.max)
    (hc : (specPureRelease m b.val none).1 = []) :
    ∃ p', Abs p' (specPureRelease m b.val none).2 ∧
      Parser.advance_adapted acc perf bc p x b = ok (p', x) := by
  obtain ⟨cs, p', h1, h2, h3⟩ := step_gen acc perf bc p m x b habs hu hb hp hraw
  rw [hc] at h1
  rw [allMatch_nil cs h1] at h3
  exact ⟨p', h2, by rw [h3]; simp [replay]⟩

theorem step_one (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (habs : Abs p m)
    (hu : m.state ≠ .Utf8) (hb : (specTransition m.state b.val).2 ≠ .BeginUtf8)
    (hp : (specTransition m.state b.val).2 ≠ .Print)
    (hraw : (specTransition m.state b.val).2 = .OscPut → p.osc_raw.val.length < Usize.max)
    (c : Call) (hc : (specPureRelease m b.val none).1 = [c]) :
    ∃ act p', act.Matches c ∧ Abs p' (specPureRelease m b.val none).2 ∧
      Parser.advance_adapted acc perf bc p x b = (do
        let y ← replay perf x [act]
        ok (p', y)) := by
  obtain ⟨cs, p', h1, h2, h3⟩ := step_gen acc perf bc p m x b habs hu hb hp hraw
  rw [hc] at h1
  obtain ⟨a, rfl, ha⟩ := allMatch_single cs c h1
  exact ⟨a, p', ha, h2, h3⟩

theorem runAdvance_cons (p : Parser C) (x : P) (b : Std.U8) (bs : List Std.U8) :
    runAdvance acc perf bc p x (b :: bs) = (do
      let (p', x') ← Parser.advance_adapted acc perf bc p x b
      runAdvance acc perf bc p' x' bs) := rfl

theorem runAdvance_silent (p p' : Parser C) (x : P) (b : Std.U8) (bs : List Std.U8)
    (h : Parser.advance_adapted acc perf bc p x b = ok (p', x)) :
    runAdvance acc perf bc p x (b :: bs) = runAdvance acc perf bc p' x bs := by
  rw [runAdvance_cons, h]; simp only [bind_tc_ok, bind_ok]; rfl

theorem runAdvance_single (p : Parser C) (x : P) (b : Std.U8) :
    runAdvance acc perf bc p x [b] = Parser.advance_adapted acc perf bc p x b := by
  rw [runAdvance_cons]
  simp only [runAdvance]
  conv => rhs; rw [← Std.bind_pure (Parser.advance_adapted acc perf bc p x b)]
  rfl

end

/-! ## Table entries used by the sequences -/

theorem tr_ground_esc : specTransition .Ground 0x1b = (.Escape, .Nop) := by decide
theorem tr_escape_osc : specTransition .Escape 0x5d = (.OscString, .Nop) := by decide
theorem tr_escape_csi : specTransition .Escape 0x5b = (.CsiEntry, .Nop) := by decide
theorem tr_osc_bel : specTransition .OscString 0x07 = (.Ground, .Nop) := by decide
theorem tr_osc_esc : specTransition .OscString 0x1b = (.Escape, .Nop) := by decide

theorem tr_osc_put (n : Nat) (h1 : 0x20 ≤ n) (h2 : n < 256) :
    specTransition .OscString n = (.Anywhere, .OscPut) := by
  have : ∀ n < 256, 0x20 ≤ n → specTransition .OscString n = (.Anywhere, .OscPut) := by
    decide +kernel
  exact this n h2 h1

/-! ## OSC model -/

section
variable {C : Type}

theorem spec_esc (m : Model C) (hg : m.state = .Ground) :
    specPureRelease m 0x1b none = ([], { clearPure m with state := .Escape }) := by
  rw [specPureRelease_eq m _ none .Escape .Nop (by simp [hg]) (by rw [hg]; exact tr_ground_esc)]
  simp [exitPure, hg, actionPure, entryPure]

theorem spec_osc_start (m : Model C) (hg : m.state = .Escape) :
    specPureRelease m 0x5d none = ([], { oscStartPure m with state := .OscString }) := by
  rw [specPureRelease_eq m _ none .OscString .Nop (by simp [hg]) (by rw [hg]; exact tr_escape_osc)]
  simp [exitPure, hg, actionPure, entryPure]

theorem spec_osc_put (m : Model C) (hg : m.state = .OscString) (c : Nat) (h1 : 0x20 ≤ c)
    (h2 : c < 256) :
    specPureRelease m c none = ([], (actionPure m .OscPut c none).2.1) := by
  rw [specPureRelease_eq m _ none .Anywhere .OscPut (by simp [hg]) (by rw [hg]; exact tr_osc_put c h1 h2)]
  by_cases h3 : c = 0x3b
  · by_cases h4 : m.oscFields.length < 16 <;> simp [actionPure, h3, h4]
  · simp [actionPure, h3]

theorem spec_osc_end (m : Model C) (hg : m.state = .OscString) (t : Nat)
    (ht : t = 0x07 ∨ t = 0x1b) :
    specPureRelease m t none =
      ((oscEndPure m t).1, if t = 0x07 then { (oscEndPure m t).2 with state := .Ground }
        else { clearPure (oscEndPure m t).2 with state := .Escape }) := by
  rcases ht with rfl | rfl
  · rw [specPureRelease_eq m _ none .Ground .Nop (by simp [hg]) (by rw [hg]; exact tr_osc_bel)]
    simp [exitPure, hg, actionPure, entryPure]
  · rw [specPureRelease_eq m _ none .Escape .Nop (by simp [hg]) (by rw [hg]; exact tr_osc_esc)]
    simp [exitPure, hg, actionPure, entryPure]

theorem osc_step_model (m : Model C) (c : Nat) (hf : m.oscFields.length ≤ 16)
    (hu : 0x3b ∉ m.oscCur) (r : List Nat) :
    (actionPure m .OscPut c none).2.1.state = m.state ∧
    (actionPure m .OscPut c none).2.1.utf8 = m.utf8 ∧
    0x3b ∉ (actionPure m .OscPut c none).2.1.oscCur ∧
    ((actionPure m .OscPut c none).2.1.oscFields.flatten ++
      (actionPure m .OscPut c none).2.1.oscCur).length ≤
      (m.oscFields.flatten ++ m.oscCur).length + 1 ∧
    ((actionPure m .OscPut c none).2.1.oscFields ++
      splitBy 0x3b ((actionPure m .OscPut c none).2.1.oscCur ++ r)).take 16 =
      (m.oscFields ++ splitBy 0x3b (m.oscCur ++ c :: r)).take 16 := by
  simp only [actionPure]
  by_cases hc : c = 0x3b
  · subst hc
    rw [splitBy_sep _ _ _ hu]
    by_cases hl : m.oscFields.length < 16
    · simp only [if_pos hl, ite_true]
      refine ⟨by simp, by simp, by simp, by simp, by simp⟩
    · simp only [if_neg hl, ite_true]
      have h16 : m.oscFields.length = 16 := by omega
      refine ⟨by simp, by simp, hu, by simp, ?_⟩
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · simp only [if_neg hc]
    refine ⟨by simp, by simp, ?_, by simp; omega, by simp⟩
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hu, fun h => hc h.symm⟩

theorem osc_end_model (m : Model C) (t : Nat) (hf : m.oscFields.length ≤ 16)
    (hu : 0x3b ∉ m.oscCur) :
    (oscEndPure m t).1 = [.oscDispatch ((m.oscFields ++ splitBy 0x3b m.oscCur).take 16)
      (decide (t = 0x07))] ∧ (oscEndPure m t).2.utf8 = m.utf8 := by
  rw [splitBy_nosep _ _ hu]
  refine ⟨?_, rfl⟩
  simp only [oscEndPure]
  by_cases hl : m.oscFields.length < 16
  · simp [hl, List.take_of_length_le (by simp; omega : (m.oscFields ++ [m.oscCur]).length ≤ 16)]
  · have h16 : m.oscFields.length = 16 := by omega
    simp [hl, List.take_append_of_le_length (by omega : 16 ≤ m.oscFields.length),
      List.take_of_length_le (by omega : m.oscFields.length ≤ 16)]

end

section
variable {C P K : Type} (acc : CharAccumulator C) (perf : Perform P) (bc : ByteCharAdapted K)

/-- A step whose transition action is `Nop` and which makes no call. -/
theorem step_nop_silent (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (habs : Abs p m)
    (hu : m.state ≠ .Utf8) (hA : (specTransition m.state b.val).2 = .Nop)
    (hc : (specPureRelease m b.val none).1 = []) :
    ∃ p', Abs p' (specPureRelease m b.val none).2 ∧
      Parser.advance_adapted acc perf bc p x b = ok (p', x) :=
  step_silent acc perf bc p m x b habs hu (by rw [hA]; decide) (by rw [hA]; decide)
    (fun h => absurd (hA.symm.trans h) (by decide)) hc

theorem osc_tail (t : Std.U8) (ht : t.val = 0x07 ∨ t.val = 0x1b) :
    ∀ (r : List Std.U8) (p : Parser C) (m : Model C) (x : P), Abs p m →
      m.state = .OscString → (∀ c ∈ r, 0x20 ≤ c.val) → 0x3b ∉ m.oscCur →
      (m.oscFields.flatten ++ m.oscCur).length + r.length ≤ Usize.max →
      ∃ act p' m', AllMatch [act]
          [.oscDispatch ((m.oscFields ++ splitBy 0x3b (m.oscCur ++ r.map (·.val))).take 16)
            (decide (t.val = 0x07))] ∧
        Abs p' m' ∧ m'.state = (if t.val = 0x07 then .Ground else .Escape) ∧ m'.utf8 = m.utf8 ∧
        runAdvance acc perf bc p x (r ++ [t]) = (do
          let y ← replay perf x [act]
          ok (p', y)) := by
  intro r
  induction r with
  | nil =>
    intro p m x habs hs _ hu _
    have hf : m.oscFields.length ≤ 16 := habs.2.2.2.2.2.2.2.1.2.1
    obtain ⟨hc, hutf⟩ := osc_end_model m t.val hf hu
    have hsp := spec_osc_end m hs t.val ht
    have hA : (specTransition m.state t.val).2 = .Nop := by
      rw [hs]; rcases ht with h | h <;> rw [h] <;> decide
    obtain ⟨act, p', hm, ha, heq⟩ := step_one acc perf bc p m x t habs (by simp [hs])
      (by rw [hA]; decide) (by rw [hA]; decide) (fun h => absurd (hA.symm.trans h) (by decide))
      _ (by rw [hsp, hc])
    refine ⟨act, p', _, ⟨by simpa using hm, trivial⟩, ha, ?_, ?_, ?_⟩
    · rw [hsp]; split <;> rfl
    · rw [hsp]; split <;> simp [clearPure, hutf]
    · rw [List.nil_append, runAdvance_single, heq]
  | cons c r ih =>
    intro p m x habs hs hr hu hlen
    have hf : m.oscFields.length ≤ 16 := habs.2.2.2.2.2.2.2.1.2.1
    have hraw0 := habs.2.2.2.2.2.2.2.1.2.2.1
    have hc20 := hr c List.mem_cons_self
    have hrawlen : p.osc_raw.val.length = (m.oscFields.flatten ++ m.oscCur).length := by
      rw [← hraw0, List.length_map]
    have hsp := spec_osc_put m hs c.val hc20 c.hBounds
    have hA : (specTransition m.state c.val) = (.Anywhere, .OscPut) := by
      rw [hs]; exact tr_osc_put c.val hc20 c.hBounds
    obtain ⟨p1, ha1, he1⟩ := step_silent acc perf bc p m x c habs (by simp [hs])
      (by rw [hA]; decide) (by rw [hA]; decide)
      (fun _ => by rw [hrawlen]; simp only [List.length_cons] at hlen; omega) (by rw [hsp])
    rw [hsp] at ha1
    have hm := osc_step_model m c.val hf hu (r.map (·.val))
    obtain ⟨act, p', m', h1, h2, h3, h4, h5⟩ := ih p1 (actionPure m .OscPut c.val none).2.1 x ha1 (hm.1.trans hs)
      (fun c h => hr c (List.mem_cons_of_mem _ h)) hm.2.2.1
      (by have := hm.2.2.2.1; simp only [List.length_cons] at hlen; omega)
    refine ⟨act, p', m', ?_, h2, h3, h4.trans hm.2.1, ?_⟩
    · rw [List.map_cons, ← hm.2.2.2.2]; exact h1
    · rw [List.cons_append, runAdvance_silent acc perf bc p p1 x c _ he1]; exact h5

end

theorem osc_sequence_spec : Osc_sequence_spec := by
  intro C P K acc perf bc p m x content t habs hg hcont hlen ht
  have h27 : (27#u8 : Std.U8).val = 0x1b := by simp
  have h93 : (93#u8 : Std.U8).val = 0x5d := by simp
  obtain ⟨p1, ha1, he1⟩ := step_nop_silent acc perf bc p m x 27#u8 habs (by simp [hg])
    (by rw [hg, h27, tr_ground_esc]) (by rw [h27, spec_esc m hg])
  rw [h27, spec_esc m hg] at ha1
  obtain ⟨p2, ha2, he2⟩ := step_nop_silent acc perf bc p1 _ x 93#u8 ha1 (by simp)
    (by rw [h93]; exact congrArg Prod.snd tr_escape_osc) (by rw [h93, spec_osc_start _ rfl])
  rw [h93, spec_osc_start _ rfl] at ha2
  obtain ⟨act, p', m', h1, h2, h3, h4, h5⟩ := osc_tail acc perf bc t ht content p2 _ x ha2 rfl
    hcont (by simp [oscStartPure]) (by simpa [oscStartPure] using hlen)
  refine ⟨act, p', m', by simpa [oscStartPure] using h1, h2, h3, ?_, ?_⟩
  · rw [h4]; simp [oscStartPure, clearPure]
  · rw [show [27#u8, 93#u8] ++ content ++ [t] = 27#u8 :: 93#u8 :: (content ++ [t]) by simp,
      runAdvance_silent acc perf bc p p1 x _ _ he1, runAdvance_silent acc perf bc p1 p2 x _ _ he2]
    exact h5
end AnstyleParseAdaptedProofs
