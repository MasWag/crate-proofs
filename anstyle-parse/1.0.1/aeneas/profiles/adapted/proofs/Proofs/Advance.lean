import Proofs.Advance.Actions

/-!
# `Parser::advance` (adapted copy `Parser.advance_adapted`)

* `parser_advance_actual : Parser_advance_actual` — the release behaviour of one step: the
  generated `advance_adapted` realizes `specPureRelease` (generic accumulator, performer and
  `ByteCharAdapted` instance satisfying `ByteCharIsCast`). `Parser_advance_actual` is defined
  here, not in `Specs.lean`; it is not a contract.
* `parser_advance_spec_no_lead_completion : Parser_advance_spec_no_lead_completion` (contract).
* `parser_advance_spec_false : ¬ Parser_advance_spec` (suspected violation V6 confirmed):
  `Ground`, byte `0xC2`, an accumulator that completes a character on every byte.
* `parser_ascii_advance_total_false : ¬ Parser_ascii_advance_total` (V5 confirmed):
  `Ground`, byte `0xC2` reaches `AsciiParser::add`, which panics.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace AnstyleParseAdaptedProofs

/-- Table facts used by the step proof, checked over all states and bytes. -/
def stepTableFacts : Bool :=
  allStates.all fun s => (List.range 256).all fun n =>
    decide (((specTransition s n).2 = .BeginUtf8 → (specTransition s n).1 = .Utf8 ∧ s = .Ground) ∧
      ((specTransition s n).2 = .OscPut → (specTransition s n).1 = .Anywhere) ∧
      ((specTransition s n).2 = .Param → 0x30 ≤ n))

theorem stepTableFacts_true : stepTableFacts = true := by decide +kernel

theorem table_facts (s : State) (n : Nat) (hn : n < 256) :
    ((specTransition s n).2 = .BeginUtf8 → (specTransition s n).1 = .Utf8 ∧ s = .Ground) ∧
    ((specTransition s n).2 = .OscPut → (specTransition s n).1 = .Anywhere) ∧
    ((specTransition s n).2 = .Param → 0x30 ≤ n) := by
  have h := stepTableFacts_true
  simp only [stepTableFacts, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s (mem_allStates s) n hn

section
variable {C : Type}

theorem specPureRelease_eq (m : Model C) (b : Nat) (o : Option (Option Char × C)) (nx : State)
    (a : Action) (hu : m.state ≠ .Utf8) (htr : specTransition m.state b = (nx, a)) :
    specPureRelease m b o =
      (if nx = .Anywhere then
        ((actionPure m a b o).1,
          if (actionPure m a b o).2.2 then { (actionPure m a b o).2.1 with state := .Ground }
          else (actionPure m a b o).2.1)
      else
        ((exitPure m b).1 ++ (actionPure (exitPure m b).2 a b o).1 ++
            (entryPure nx (actionPure (exitPure m b).2 a b o).2.1 b).1,
          { (entryPure nx (actionPure (exitPure m b).2 a b o).2.1 b).2 with state := nx })) := by
  unfold specPureRelease specPure
  cases hs : m.state <;> simp only [hs] at htr hu ⊢
  all_goals try exact absurd rfl hu
  all_goals rw [htr]
  all_goals cases nx <;> simp
theorem specPure_eq (m : Model C) (b : Nat) (o : Option (Option Char × C)) (nx : State)
    (a : Action) (hu : m.state ≠ .Utf8) (htr : specTransition m.state b = (nx, a)) :
    specPure m b o =
      (if nx = .Anywhere then
        ((actionPure m a b o).1,
          if (actionPure m a b o).2.2 then { (actionPure m a b o).2.1 with state := .Ground }
          else (actionPure m a b o).2.1)
      else
        ((exitPure m b).1 ++ (actionPure (exitPure m b).2 a b o).1 ++
            (entryPure nx (actionPure (exitPure m b).2 a b o).2.1 b).1,
          { (entryPure nx (actionPure (exitPure m b).2 a b o).2.1 b).2 with
            state := if (actionPure (exitPure m b).2 a b o).2.2 then .Ground else nx })) := by
  unfold specPure
  cases hs : m.state <;> simp only [hs] at htr hu ⊢
  all_goals try exact absurd rfl hu
  all_goals rw [htr]
  all_goals cases nx <;> simp

theorem actionPure_produced (m : Model C) (a : Action) (b : Nat) (o : Option (Option Char × C))
    (ha : a ≠ .BeginUtf8) : (actionPure m a b o).2.2 = false := by
  cases a <;> simp only [actionPure] <;> (try split) <;> (try split) <;> (try split) <;> first | rfl | exact absurd rfl ha

end

section
variable {C P K : Type} (acc : CharAccumulator C) (perf : Perform P) (bc : ByteCharAdapted K)

theorem exit_spec (p : Parser C) (m : Model C) (b : Std.U8) (hs : p.state = m.state)
    (h : Inv p m) :
    AOk perf (fun x => exitGen acc perf bc p x b) p (exitPure m b.val).1 (exitPure m b.val).2 := by
  unfold exitGen exitPure
  cases hm : m.state <;> simp only [hs, hm]
  case DcsPassthrough =>
    exact ⟨_, p, fun x => act_unhook acc perf bc p x b, ⟨trivial, trivial⟩, h, rfl⟩
  case OscString => exact act_oscend acc perf bc p m b h
  all_goals exact ⟨[], p, fun x => (run_nil perf x p).symm, trivial, h, rfl⟩

theorem entry_spec (nx : State) (p : Parser C) (m : Model C) (b : Std.U8) (h : Inv p m) :
    AOk perf (fun x => entryGen acc perf bc nx p x b) p (entryPure nx m b.val).1
      (entryPure nx m b.val).2 := by
  unfold entryGen entryPure
  cases nx <;> simp only
  case CsiEntry =>
    exact aok_callfree acc perf bc _ (by simp) p b _ (act_clear acc unitPerf bc p m () b h)
  case DcsEntry =>
    exact aok_callfree acc perf bc _ (by simp) p b _ (act_clear acc unitPerf bc p m () b h)
  case Escape =>
    exact aok_callfree acc perf bc _ (by simp) p b _ (act_clear acc unitPerf bc p m () b h)
  case DcsPassthrough => exact act_hook acc perf bc p m b h
  case OscString =>
    exact aok_callfree acc perf bc _ (by simp) p b _ (act_oscstart acc unitPerf bc p m () b h)
  all_goals exact ⟨[], p, fun x => (run_nil perf x p).symm, trivial, h, rfl⟩

theorem compose3 (g1 : P → Result (Parser C × P)) (g2 g3 : Parser C → P → Result (Parser C × P))
    (fin : Parser C → Parser C) (c1 c2 c3 : List ActualCall) (p1 p2 p3 : Parser C)
    (h1 : ∀ y, g1 y = Run perf y c1 p1) (h2 : ∀ y, g2 p1 y = Run perf y c2 p2)
    (h3 : ∀ y, g3 p2 y = Run perf y c3 p3) (x : P) :
    (do
      let (q1, y1) ← g1 x
      let (q2, y2) ← g2 q1 y1
      let (q3, y3) ← g3 q2 y2
      ok (fin q3, y3)) = Run perf x (c1 ++ c2 ++ c3) (fin p3) := by
  simp only [h1, Run, bind_tc_eq, Std.bind_assoc, bind_ok, replay_append]
  congr 1; funext y1
  show (do let (q2, y2) ← g2 p1 y1; let (q3, y3) ← g3 q2 y2; ok (fin q3, y3)) = _
  simp only [h2, Run, bind_tc_eq, Std.bind_assoc, bind_ok]
  congr 1; funext y2
  show (do let (q3, y3) ← g3 p2 y2; ok (fin q3, y3)) = _
  simp only [h3, Run, bind_tc_eq, Std.bind_assoc, bind_ok]

theorem needsAdd_eq (m : Model C) (b : Nat) (hu : m.state ≠ .Utf8) :
    needsAdd m b = decide ((specTransition m.state b).2 = .BeginUtf8) := by
  unfold needsAdd; cases h : m.state <;> simp_all

theorem addStep_none (m : Model C) (b : Std.U8) (hn : needsAdd m b.val = false) :
    addStep acc m b = ok none := by
  simp [addStep, hn]

theorem addStep_some (m : Model C) (b : Std.U8) (hn : needsAdd m b.val = true) :
    addStep acc m b = (do let r ← acc.add m.utf8 b; ok (some r)) := by
  simp [addStep, hn]

theorem stepRealizes_none (m : Model C) (x : P) (b : Std.U8)
    (spec : Option (Option Char × C) → List Call × Model C) (res : Result (Parser C × P))
    (hn : needsAdd m b.val = false) (cs : List ActualCall) (p' : Parser C)
    (hres : res = Run perf x cs p') (hm : AllMatch cs (spec none).1) (ha : Abs p' (spec none).2) :
    StepRealizes acc perf m x b spec res := by
  refine ⟨fun _ => (cs, p'), fun o ho => ?_, ?_⟩
  · rw [addStep_none acc m b hn] at ho
    cases Result.ok_injective ho
    exact ⟨hm, ha⟩
  · rw [addStep_none acc m b hn, hres]; simp only [bind_tc_ok, bind_ok]; rfl

theorem stepRealizes_add (m : Model C) (x : P) (b : Std.U8)
    (spec : Option (Option Char × C) → List Call × Model C) (res : Result (Parser C × P))
    (hn : needsAdd m b.val = true)
    (F : Option (Option Char × C) → List ActualCall × Parser C)
    (hres : res = (do
      let r ← acc.add m.utf8 b
      let y ← replay perf x (F (some r)).1
      ok ((F (some r)).2, y)))
    (hgood : ∀ r, acc.add m.utf8 b = ok r →
      AllMatch (F (some r)).1 (spec (some r)).1 ∧ Abs (F (some r)).2 (spec (some r)).2) :
    StepRealizes acc perf m x b spec res := by
  refine ⟨F, fun o ho => ?_, ?_⟩
  · rw [addStep_some acc m b hn] at ho
    obtain ⟨r, hr, hor⟩ := bind_eq_ok _ _ _ ho
    cases Result.ok_injective hor
    exact hgood r hr
  · rw [addStep_some acc m b hn, hres]
    simp only [bind_tc_eq, Std.bind_assoc, bind_ok]

/-- The accumulator outcome as the generated code uses it: print a returned character. -/
def accF (p : Parser C) (st : State) : Option (Option Char × C) → List ActualCall × Parser C
  | some (some c, c') => ([.print c], { p with state := st, utf8_parser := c' })
  | some (none, c') => ([], { p with state := st, utf8_parser := c' })
  | none => ([], p)

theorem process_utf8_eq (p : Parser C) (x : P) (b : Std.U8) :
    Parser.process_utf8 acc perf p x b = (do
      let r ← acc.add p.utf8_parser b
      let y ← replay perf x (accF p (if r.1.isSome then .Ground else p.state) (some r)).1
      ok ((accF p (if r.1.isSome then .Ground else p.state) (some r)).2, y)) := by
  unfold Parser.process_utf8
  congr 1; funext r
  obtain ⟨oc, c'⟩ := r
  cases oc <;> simp [accF, replay, ActualCall.run]

theorem inv_set (p : Parser C) (m : Model C) (h : Inv p m) (s s' : State) (c' : C) :
    Inv { p with state := s, utf8_parser := c' } { m with state := s', utf8 := c' } := by
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, -⟩ := h
  exact ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, rfl⟩

theorem inv_state (p : Parser C) (m : Model C) (h : Inv p m) (s s' : State) :
    Inv { p with state := s } { m with state := s' } := h

theorem pa_begin (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .BeginUtf8 b =
      Parser.process_utf8 acc perf p x b := rfl

end

/-- Release behaviour of one `advance` step (not a contract of `Specs.lean`): as
`Parser_advance_spec`, but against `specPureRelease`, i.e. a character completed by
`BeginUtf8` is printed and the parser is left in `Utf8`. -/
def Parser_advance_actual : Prop :=
  ∀ {C P K : Type} (acc : CharAccumulator C) (perf : Perform P) (bc : ByteCharAdapted K),
    ByteCharIsCast bc →
    ∀ (p : Parser C) (m : Model C) (x : P) (b : Std.U8),
      Abs p m → p.osc_raw.val.length < Usize.max →
      StepRealizes acc perf m x b (specPureRelease m b.val)
        (Parser.advance_adapted acc perf bc p x b)

/-- One step, with the `ByteCharIsCast` and OSC-capacity premises needed only for the steps
whose action is `Print` resp. `OscPut`. -/
theorem advance_step {C P K : Type} (acc : CharAccumulator C) (perf : Perform P)
    (bc : ByteCharAdapted K) (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (habs : Abs p m)
    (hbc : m.state ≠ .Utf8 → (specTransition m.state b.val).2 = .Print → ByteCharIsCast bc)
    (hraw : m.state ≠ .Utf8 → (specTransition m.state b.val).2 = .OscPut →
      p.osc_raw.val.length < Usize.max) :
    StepRealizes acc perf m x b (specPureRelease m b.val)
      (Parser.advance_adapted acc perf bc p x b) := by
  obtain ⟨hst, hany, hinv⟩ := habs
  by_cases hu : m.state = .Utf8
  · have hps : p.state = .Utf8 := hst.trans hu
    have hn : needsAdd m b.val = true := by simp [needsAdd, hu]
    rw [advance_utf8 acc perf bc p x b hps, process_utf8_eq]
    refine stepRealizes_add acc perf m x b _ _ hn
      (fun o => accF p (match o with | some (some _, _) => .Ground | _ => p.state) o) ?_ ?_
    · rw [hinv.2.2.2.2.2.2.2]
      congr 1; funext r; obtain ⟨oc, c'⟩ := r; cases oc <;> rfl
    · intro r hr
      obtain ⟨oc, c'⟩ := r
      cases oc with
      | none =>
        simp only [specPureRelease, specPure, hu, accumulate, accF, Bool.false_eq_true, if_false]
        exact ⟨trivial, hps, by simp, inv_set p m hinv _ _ c'⟩
      | some c =>
        simp only [specPureRelease, specPure, hu, accumulate, accF]
        exact ⟨⟨rfl, trivial⟩, rfl, by simp, inv_set p m hinv _ _ c'⟩
  · have hps : p.state ≠ .Utf8 := hst ▸ hu
    have hf := table_facts m.state b.val b.hBounds
    have hn := needsAdd_eq m b.val hu
    rw [advance_shape acc perf bc p x b hps, hst, stateChange m.state b]
    simp only [bind_tc_ok, bind_ok]
    generalize htr : specTransition m.state b.val = t at hf hn hbc hraw ⊢
    obtain ⟨nx, a⟩ := t
    simp only at hf hn
    show StepRealizes acc perf m x b (specPureRelease m b.val)
      (Parser.perform_state_change_adapted acc perf bc p x nx a b)
    by_cases hbu : a = .BeginUtf8
    · obtain ⟨rfl, hg⟩ := hf.1 hbu
      subst hbu
      have hn' : needsAdd m b.val = true := by simp [hn]
      have hpg : p.state = .Ground := hst.trans hg
      rw [psc_shape acc perf bc p x .Utf8 .BeginUtf8 b (by decide)]
      refine stepRealizes_add acc perf m x b _ _ hn' (accF p .Utf8) ?_ ?_
      · simp only [exitGen, hpg, entryGen, pa_begin, bind_tc_ok, bind_ok]
        show (do
          let (p2, x2) ← Parser.process_utf8 acc perf p x b
          ok ({ p2 with state := .Utf8 }, x2)) = _
        unfold Parser.process_utf8
        rw [hinv.2.2.2.2.2.2.2]
        simp only [bind_tc_eq, Std.bind_assoc]
        congr 1; funext r
        obtain ⟨oc, c'⟩ := r
        cases oc <;> simp [accF, replay, ActualCall.run]
      · intro r hr
        obtain ⟨oc, c'⟩ := r
        rw [specPureRelease_eq m b.val _ .Utf8 .BeginUtf8 hu htr, if_neg (by decide)]
        cases oc <;> simp only [exitPure, hg, actionPure, accumulate, entryPure, accF,
          List.nil_append, List.append_nil]
        · exact ⟨trivial, rfl, by simp, inv_set p m hinv _ _ c'⟩
        · exact ⟨⟨rfl, trivial⟩, rfl, by simp, inv_set p m hinv _ _ c'⟩
    · have hn' : needsAdd m b.val = false := by simp [hn, hbu]
      have hpar : a = .Param → 0x30 ≤ b.val := hf.2.2
      by_cases hnxa : nx = .Anywhere
      · subst hnxa
        rw [psc_anywhere]
        obtain ⟨⟨cs, p', heq, hm, hi, hs⟩, hpr, hst'⟩ :=
          action_spec acc perf bc a (hbc hu) hbu p m b hinv (hraw hu) hpar none
        refine stepRealizes_none acc perf m x b _ _ hn' cs p' (heq x) ?_ ?_
        · rw [specPureRelease_eq m b.val none .Anywhere a hu htr]; simpa using hm
        · rw [specPureRelease_eq m b.val none .Anywhere a hu htr]
          simp only [if_true, hpr, Bool.false_eq_true, if_false]
          exact ⟨by rw [hs, hst, hst'], by rw [hst']; exact hany, hi⟩
      · rw [psc_shape acc perf bc p x nx a b hnxa]
        obtain ⟨c1, p1, heq1, hm1, hi1, hs1⟩ := exit_spec acc perf bc p m b hst hinv
        obtain ⟨⟨c2, p2, heq2, hm2, hi2, hs2⟩, hpr, -⟩ :=
          action_spec acc perf bc a (hbc hu) hbu p1 (exitPure m b.val).2 b hi1
            (fun h => absurd (hf.2.1 h) hnxa) hpar none
        obtain ⟨c3, p3, heq3, hm3, hi3, hs3⟩ :=
          entry_spec acc perf bc nx p2 (actionPure (exitPure m b.val).2 a b.val none).2.1 b hi2
        refine stepRealizes_none acc perf m x b _ _ hn' (c1 ++ c2 ++ c3)
          { p3 with state := nx } (compose3 perf _ _ _ (fun q => { q with state := nx })
            c1 c2 c3 p1 p2 p3 heq1 heq2 heq3 x) ?_ ?_
        · rw [specPureRelease_eq m b.val none nx a hu htr, if_neg hnxa]
          exact allMatch_append _ _ _ _ (allMatch_append _ _ _ _ hm1 hm2) hm3
        · rw [specPureRelease_eq m b.val none nx a hu htr, if_neg hnxa]
          exact ⟨rfl, hnxa, hi3⟩
theorem parser_advance_actual : Parser_advance_actual :=
  fun acc perf bc hbc p m x b habs hraw =>
    advance_step acc perf bc p m x b habs (fun _ _ => hbc) (fun _ _ => hraw)

section
variable {C P : Type} (acc : CharAccumulator C) (perf : Perform P)

theorem stepRealizes_congr (m : Model C) (x : P) (b : Std.U8)
    (spec1 spec2 : Option (Option Char × C) → List Call × Model C) (res : Result (Parser C × P))
    (h : StepRealizes acc perf m x b spec1 res)
    (heq : ∀ o, addStep acc m b = ok o → spec1 o = spec2 o) :
    StepRealizes acc perf m x b spec2 res := by
  obtain ⟨F, hF, hres⟩ := h
  exact ⟨F, fun o ho => heq o ho ▸ hF o ho, hres⟩

end

/-- Task 1: `Parser_advance_spec_no_lead_completion`. -/
theorem parser_advance_spec_no_lead_completion : Parser_advance_spec_no_lead_completion := by
  intro C P K acc perf bc hbc p m x b habs hraw hlead
  refine stepRealizes_congr acc perf m x b _ _ _ (parser_advance_actual acc perf bc hbc p m x b habs hraw)
    (fun o ho => ?_)
  by_cases hu : m.state = .Utf8
  · simp [specPureRelease, hu]
  have hn := needsAdd_eq m b.val hu
  generalize htr : specTransition m.state b.val = t at hn hlead
  obtain ⟨nx, a⟩ := t
  rw [specPureRelease_eq m b.val o nx a hu htr, specPure_eq m b.val o nx a hu htr]
  by_cases hnx : nx = .Anywhere
  · simp only [hnx, if_true]
  simp only [hnx, if_false]
  have hpr : (actionPure (exitPure m b.val).2 a b.val o).2.2 = false := by
    by_cases hbu : a = .BeginUtf8
    · subst hbu
      have hn' : needsAdd m b.val = true := by simp [hn]
      rw [addStep_some acc m b hn'] at ho
      obtain ⟨r, hr, hor⟩ := bind_eq_ok _ _ _ ho
      cases Result.ok_injective hor
      have h1 := hlead hu rfl r hr
      obtain ⟨oc, c'⟩ := r
      simp only at h1
      subst h1
      rfl
    · exact actionPure_produced _ a _ o hbu
  simp only [hpr, Bool.false_eq_true, if_false]
/-! ## Counterexamples (V6, V5) -/

/-- A parser in `Ground` with empty storage. -/
def groundParser {C : Type} (c : C) : Parser C :=
  { state := .Ground, intermediates := Array.repeat 2#usize 0#u8, intermediate_idx := 0#usize,
    params := ⟨Array.repeat 32#usize 0#u8, Array.repeat 32#usize 0#u16, 0#u8, 0#usize⟩,
    param := 0#u16, osc_raw := alloc.vec.Vec.new Std.U8,
    osc_params := Array.repeat 16#usize (0#usize, 0#usize), osc_num_params := 0#usize,
    ignoring := false, utf8_parser := c }

theorem groundParser_abs {C : Type} (c : C) : Abs (groundParser c) (initModel c) := by
  refine ⟨rfl, by simp [initModel], by simp [groundParser, initModel], by simp [initModel],
    by simp [initModel], ⟨⟨by simp [initModel], by simp [groundParser, totalValues, initModel],
      by simp [groundParser], by simp [groundParser, initModel], by simp [initModel]⟩, by simp [groundParser, initModel], by simp [initModel]⟩,
    by simp [groundParser, initModel], ⟨by simp [groundParser, initModel], by simp [initModel],
      by simp [groundParser, initModel], by simp [initModel]⟩, rfl, rfl⟩

theorem groundParser_raw {C : Type} (c : C) :
    (groundParser c).osc_raw.val.length < Usize.max := by
  simp [groundParser]; scalar_tac

/-- The release cast as a `ByteCharAdapted` instance. -/
def castBC : ByteCharAdapted Unit := { byte_char := fun b => ok (Char.ofNat b.val) }

theorem castBC_cast : ByteCharIsCast castBC := fun _ => rfl

/-- An accumulator that completes a character on every byte. -/
def eagerAcc : CharAccumulator Unit :=
  { coredefaultDefaultInst := { default := ok () }, add := fun _ _ => ok (some 'a', ()) }

theorem replay_unit (l : List ActualCall) : replay unitPerf () l = ok () := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simpa [replay, ActualCall.run, unitPerf] using ih

/-- Task 2 (V6): `Parser_advance_spec` is false. From `Ground`, the lead byte `0xC2` with an
accumulator that completes a character immediately: `specPure` returns to `Ground`, the
generated code ends in `Utf8`. -/
theorem parser_advance_spec_false : ¬ Parser_advance_spec := by
  intro h
  have hs := h eagerAcc unitPerf castBC castBC_cast (groundParser ()) (initModel ()) () 0xC2#u8
    (groundParser_abs ()) (groundParser_raw ())
  have ha := parser_advance_actual eagerAcc unitPerf castBC castBC_cast (groundParser ())
    (initModel ()) () 0xC2#u8 (groundParser_abs ()) (groundParser_raw ())
  obtain ⟨F, hF, hres⟩ := hs
  obtain ⟨G, hG, hres'⟩ := ha
  have hadd : addStep eagerAcc (initModel ()) 0xC2#u8 = ok (some (some 'a', ())) := by
    rw [addStep_some eagerAcc _ _ (by decide)]; simp [eagerAcc]
  simp only [hadd, bind_tc_ok, bind_ok, replay_unit] at hres hres'
  have heq := hres.symm.trans hres'
  simp only [Result.ok.injEq, Prod.mk.injEq] at heq
  have h1 := (hF _ hadd).2.1
  have h2 := (hG _ hadd).2.1
  rw [heq.1, h2] at h1
  have hp : (specPure (initModel ()) 0xC2 (some (some 'a', ()))).2.state = .Ground := by decide
  have hr : (specPureRelease (initModel ()) 0xC2 (some (some 'a', ()))).2.state = .Utf8 := by
    decide
  have hb : (0xC2#u8 : Std.U8).val = 0xC2 := by simp
  rw [hb, hp, hr] at h1
  cases h1

/-- Task 3 (V5): `Parser_ascii_advance_total` is false: byte `0xC2` in `Ground` reaches
`AsciiParser::add`, which panics. -/
theorem parser_ascii_advance_total_false : ¬ Parser_ascii_advance_total := by
  intro h
  have hpt : PerformTotal unitPerf := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> exact ⟨(), rfl⟩
  obtain ⟨r, hr⟩ := h unitPerf castBC castBC_cast hpt (groundParser ()) (initModel ()) () 0xC2#u8
    (groundParser_abs ()) (groundParser_raw ())
  obtain ⟨G, -, hres⟩ := parser_advance_actual asciiAcc unitPerf castBC castBC_cast (groundParser ())
    (initModel ()) () 0xC2#u8 (groundParser_abs ()) (groundParser_raw ())
  rw [hres, addStep_some asciiAcc _ _ (by decide)] at hr
  simp [asciiAcc, AsciiParser.Insts.Anstyle_parseCharAccumulator.add] at hr
end AnstyleParseAdaptedProofs
