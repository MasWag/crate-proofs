import Proofs.Advance.Params

/-!
# `Parser::advance` (adapted profile): basic definitions and shape lemmas

`Inv` is `Abs` without its two state conjuncts. `Run` is "replay these calls, then return this
parser". `psc_shape` reshapes the generated `perform_state_change_adapted` into exit action,
transition action, entry action; `advance_shape` reduces `advance_adapted` to
`state_change_adapted` followed by `perform_state_change_adapted` (outside `Utf8`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec

namespace AnstyleParseAdaptedProofs

section
variable {C P K : Type}

/-- `Abs` without the two state conjuncts. -/
def Inv (p : Parser C) (m : Model C) : Prop :=
  p.intermediate_idx.val = m.intermediates.length ∧ m.intermediates.length ≤ 2 ∧
  (p.intermediates.val.take m.intermediates.length).map (·.val) = m.intermediates ∧
  ParamsOpen p.params m.groups m.openLen ∧
  p.param.val = m.param ∧
  OscRepr p m.oscFields m.oscCur ∧
  p.ignoring = m.ignoring ∧
  p.utf8_parser = m.utf8

theorem abs_iff (p : Parser C) (m : Model C) :
    Abs p m ↔ p.state = m.state ∧ m.state ≠ .Anywhere ∧ Inv p m := Iff.rfl

/-- Replay `cs`, then return `p'`. -/
def Run (perf : Perform P) (x : P) (cs : List ActualCall) (p' : Parser C) :
    Result (Parser C × P) := do
  let y ← replay perf x cs
  ok (p', y)

theorem replay_nil (perf : Perform P) (x : P) : replay perf x [] = ok x := by simp [replay]

theorem replay_cons (perf : Perform P) (x : P) (a : ActualCall) (l : List ActualCall) :
    replay perf x (a :: l) = (do let y ← a.run perf x; replay perf y l) := by simp [replay]

theorem replay_append (perf : Perform P) (x : P) (l1 l2 : List ActualCall) :
    replay perf x (l1 ++ l2) = (do let y ← replay perf x l1; replay perf y l2) := by
  induction l1 generalizing x with
  | nil => simp [replay]
  | cons a l ih => simp [replay, ih]

theorem replay_single (perf : Perform P) (x : P) (a : ActualCall) :
    replay perf x [a] = a.run perf x := by simp [replay]

theorem allMatch_append (a1 a2 : List ActualCall) (c1 c2 : List Call)
    (h1 : AllMatch a1 c1) (h2 : AllMatch a2 c2) : AllMatch (a1 ++ a2) (c1 ++ c2) := by
  induction a1 generalizing c1 with
  | nil => cases c1 <;> simp_all [AllMatch]
  | cons a l ih =>
    cases c1 with
    | nil => simp [AllMatch] at h1
    | cons c cs => exact ⟨h1.1, ih cs h1.2⟩

theorem run_nil (perf : Perform P) (x : P) (p' : Parser C) : Run perf x [] p' = ok (p', x) := by
  simp [Run, replay]

theorem run_single (perf : Perform P) (x : P) (a : ActualCall) (p' : Parser C) :
    Run perf x [a] p' = (do let y ← a.run perf x; ok (p', y)) := by
  simp [Run, replay]

theorem bind_eq_ok {α β : Type} (m : Result α) (f : α → Result β) (v : β)
    (h : Std.bind m f = ok v) : ∃ a, m = ok a ∧ f a = ok v := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    rw [bind_vis] at h
    exact absurd h vis_not_ok
  | div =>
    rw [bind_div] at h
    exact absurd h div_not_ok

variable (acc : CharAccumulator C) (perf : Perform P) (bc : ByteCharAdapted K)

/-- Exit action, in the generated form (all arms listed, in the generated order). -/
def exitGen (p : Parser C) (x : P) (b : Std.U8) : Result (Parser C × P) :=
  match p.state with
  | .Anywhere => ok (p, x)
  | .CsiEntry => ok (p, x)
  | .CsiIgnore => ok (p, x)
  | .CsiIntermediate => ok (p, x)
  | .CsiParam => ok (p, x)
  | .DcsEntry => ok (p, x)
  | .DcsIgnore => ok (p, x)
  | .DcsIntermediate => ok (p, x)
  | .DcsParam => ok (p, x)
  | .DcsPassthrough => Parser.perform_action_adapted acc perf bc p x .Unhook b
  | .Escape => ok (p, x)
  | .EscapeIntermediate => ok (p, x)
  | .Ground => ok (p, x)
  | .OscString => Parser.perform_action_adapted acc perf bc p x .OscEnd b
  | .SosPmApcString => ok (p, x)
  | .Utf8 => ok (p, x)

/-- Entry action of the generated `perform_state_change`. -/
def entryGen (nx : State) (p : Parser C) (x : P) (b : Std.U8) : Result (Parser C × P) :=
  match nx with
  | .CsiEntry | .DcsEntry | .Escape => Parser.perform_action_adapted acc perf bc p x .Clear b
  | .DcsPassthrough => Parser.perform_action_adapted acc perf bc p x .Hook b
  | .OscString => Parser.perform_action_adapted acc perf bc p x .OscStart b
  | _ => ok (p, x)

theorem pa_nop (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .Nop b = ok (p, x) := rfl

theorem psc_anywhere (p : Parser C) (x : P) (a : Action) (b : Std.U8) :
    Parser.perform_state_change_adapted acc perf bc p x .Anywhere a b =
      Parser.perform_action_adapted acc perf bc p x a b := rfl

set_option maxHeartbeats 4000000 in
theorem psc_shape (p : Parser C) (x : P) (nx : State) (a : Action) (b : Std.U8)
    (hnx : nx ≠ .Anywhere) :
    Parser.perform_state_change_adapted acc perf bc p x nx a b = (do
      let (p1, x1) ← exitGen acc perf bc p x b
      let (p2, x2) ← Parser.perform_action_adapted acc perf bc p1 x1 a b
      let (p3, x3) ← entryGen acc perf bc nx p2 x2 b
      ok ({ p3 with state := nx }, x3)) := by
  cases nx <;> cases a <;> (try exact absurd rfl hnx) <;>
    simp only [Parser.perform_state_change_adapted, entryGen, pa_nop, bind_ok] <;> rfl

theorem advance_shape (p : Parser C) (x : P) (b : Std.U8) (hs : p.state ≠ .Utf8) :
    Parser.advance_adapted acc perf bc p x b = (do
      let (nx, a) ← state.state_change_adapted p.state b
      Parser.perform_state_change_adapted acc perf bc p x nx a b) := by
  unfold Parser.advance_adapted
  cases h : p.state <;> simp only [h] at hs ⊢
  exact absurd rfl hs

theorem advance_utf8 (p : Parser C) (x : P) (b : Std.U8) (hs : p.state = .Utf8) :
    Parser.advance_adapted acc perf bc p x b = Parser.process_utf8 acc perf p x b := by
  unfold Parser.advance_adapted
  simp only [hs]

end
end AnstyleParseAdaptedProofs
