import Frozen

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace ReleaseProofs
variable {C P : Type}

def Inv (p : Parser C) (m : Model C) : Prop :=
  p.intermediate_idx.val = m.intermediates.length ∧ m.intermediates.length ≤ 2 ∧
  (p.intermediates.val.take m.intermediates.length).map (·.val) = m.intermediates ∧
  ParamsOpen p.params m.groups m.openLen ∧
  p.param.val = m.param ∧
  OscRepr p m.oscFields m.oscCur ∧
  p.ignoring = m.ignoring ∧
  p.utf8_parser = m.utf8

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

variable (acc : CharAccumulator C) (perf : Perform P)

theorem addStep_some (m : Model C) (b : Std.U8) (hn : needsAdd m b.val = true) :
    addStep acc m b = (do let r ← acc.add m.utf8 b; ok (some r)) := by
  simp [addStep, hn]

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
    simp only [Std.bind_assoc, bind_ok]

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

/-- Release helper called by the UTF-8 branch. The calls and post-state are
    the ones in the frozen one-byte specification. -/
theorem utf8_step (p : Parser C) (m : Model C) (x : P) (b : Std.U8)
    (habs : Abs p m) (hu : m.state = .Utf8) :
    StepRealizes acc perf m x b (specPure m b.val) (Parser.process_utf8 acc perf p x b) := by
  obtain ⟨hst, _, hinv⟩ := habs
  have hps : p.state = .Utf8 := hst.trans hu
  have hn : needsAdd m b.val = true := by simp [needsAdd, hu]
  rw [process_utf8_eq]
  refine stepRealizes_add acc perf m x b _ _ hn
    (fun o => accF p (match o with | some (some _, _) => .Ground | _ => p.state) o) ?_ ?_
  · rw [hinv.2.2.2.2.2.2.2]
    congr 1; funext r; obtain ⟨oc, c'⟩ := r; cases oc <;> rfl
  · rintro ⟨oc,c'⟩ _
    cases oc with
    | none =>
      simp only [specPure, hu, accumulate, accF, Bool.false_eq_true, ite_false]
      exact ⟨trivial, hps, by simp, inv_set p m hinv _ _ c'⟩
    | some c =>
      simp only [specPure, hu, accumulate, accF]
      exact ⟨⟨rfl, trivial⟩, rfl, by simp, inv_set p m hinv _ _ c'⟩

end ReleaseProofs
