import Proofs.Table

/-!
# Conversions, iterator constructors, defaults, `AsciiParser::add` and `Parser` equality
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse

set_option linter.deprecated false
open AnstyleParseAdaptedSpec

namespace AnstyleParseAdaptedProofs

theorem statesLen : (state.definitions.STATES.val).length = 16 := by simp
theorem actionsLen : (state.definitions.ACTIONS.val).length = 16 := by simp

theorem stateTryFrom : State_try_from_spec := by
  intro raw
  unfold state.definitions.state_try_from_adapted
  have hc := U8.cast_Usize_val_eq raw
  have hl : (state.definitions.STATES.to_slice.len).val = 16 := by simp
  by_cases h : raw.val < 16
  · have hs := states_getD raw.val h
    simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq, hc, hs]
    rw [if_pos (by rw [UScalar.lt_equiv, hc, hl]; exact h)]
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show raw.val < (state.definitions.STATES.val).length by simp; omega)]
  · have hs : stateOfNat raw.val = none := by
      have := raw.hBounds
      revert h; generalize raw.val = n; intro h
      match n, h with
      | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h
      | 12, h | 13, h | 14, h | 15, h => omega
      | n + 16, _ => rfl
    simp only [lift, bind_ok, hs]
    rw [if_neg (by rw [UScalar.lt_equiv, hc, hl]; exact h)]

theorem actionTryFrom : Action_try_from_spec := by
  intro raw
  unfold state.definitions.action_try_from_adapted
  have hc := U8.cast_Usize_val_eq raw
  have hl : (state.definitions.ACTIONS.to_slice.len).val = 16 := by simp
  by_cases h : raw.val < 16
  · have hs := actions_getD raw.val h
    simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq, hc, hs]
    rw [if_pos (by rw [UScalar.lt_equiv, hc, hl]; exact h)]
    rw [List.getElem?_eq_getElem (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show raw.val < (state.definitions.ACTIONS.val).length by simp; omega)]
  · have hs : actionOfNat raw.val = none := by
      have := raw.hBounds
      revert h; generalize raw.val = n; intro h
      match n, h with
      | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h
      | 12, h | 13, h | 14, h | 15, h => omega
      | n + 16, _ => rfl
    simp only [lift, bind_ok, hs]
    rw [if_neg (by rw [UScalar.lt_equiv, hc, hl]; exact h)]


theorem paramsIter : Params_iter_spec := by
  intro p gs h
  exact ⟨_, rfl, rfl, h, Nat.zero_le _, by simp [groupStart]⟩

theorem paramsIntoIter : Params_into_iter_spec := by
  intro p gs h
  exact ⟨_, rfl, rfl, h, Nat.zero_le _, by simp [groupStart]⟩

/-- V5: `AsciiParser::add` panics on every byte (its body is `unreachable!`). -/
theorem asciiAdd_fails (a : AsciiParser) (b : Std.U8) :
    AsciiParser.Insts.Anstyle_parseCharAccumulator.add a b = fail .panic := rfl

theorem asciiParserAdd_refuted : ¬ AsciiParser_add_spec := by
  intro h
  obtain ⟨r, hr, -⟩ := h () 0#u8
  rw [asciiAdd_fails] at hr
  exact absurd hr (by simp)

theorem performDefaults : Perform_default_methods_spec := by
  intro S x c b p s i fs
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The value of `Params::default`. -/
def params0 : params.Params :=
  { subparams := Array.repeat 32#usize 0#u8, params := Array.repeat 32#usize 0#u16,
    current_subparams := 0#u8, len := 0#usize }

theorem paramsDefault_eq : params.Params.Insts.CoreDefaultDefault.default = ok params0 := by
  simp [params.Params.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, params0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem params0_open : ParamsOpen params0 [] 0 := by
  refine ⟨⟨by simp, by simp [params0, totalValues], by simp [params0], by simp [params0], by simp⟩,
    by simp [params0], by simp⟩

/-- The parser built by `Default` from an accumulator value. -/
def parser0 {C : Type} (c0 : C) : Parser C :=
  { state := .Ground, intermediates := Array.repeat 2#usize 0#u8, intermediate_idx := 0#usize,
    params := params0, param := 0#u16, osc_raw := alloc.vec.Vec.new Std.U8,
    osc_params := Array.repeat 16#usize (0#usize, 0#usize), osc_num_params := 0#usize,
    ignoring := false, utf8_parser := c0 }

theorem parser0_abs {C : Type} (c0 : C) : Abs (parser0 c0) (initModel c0) := by
  refine ⟨rfl, by simp [initModel], by simp [parser0, initModel], by simp [initModel],
    by simp [initModel], params0_open, by simp [parser0, initModel], ?_, rfl, rfl⟩
  refine ⟨by simp [parser0, initModel], by simp [initModel], by simp [parser0, initModel], by simp [initModel]⟩

theorem parserDefault : Parser_default_spec := by
  intro C acc
  refine ⟨parser0, fun c0 _ => parser0_abs c0, ?_⟩
  have hs : state.definitions.State.Insts.CoreDefaultDefault.default = ok .Ground := rfl
  simp only [Parser.default_adapted, paramsDefault_eq, hs, bind_ok]
  rfl

/-- `C = Unit` with `==` always true (decides equality on `Unit`). -/
def unitEq : core.cmp.PartialEq Unit Unit := { eq := fun _ _ => ok true }
def unitAcc : CharAccumulator Unit :=
  { coredefaultDefaultInst := { default := ok () }, add := fun c _ => ok (none, c) }

theorem unitEq_decides : EqDecides unitEq := fun a b => ⟨true, rfl, by simp⟩

/-- A parser in the initial abstract state whose `params` storage holds a stale value 5
in slot 0 beyond `len = 0`. (A reachable parser fed `ESC [ 5 m ESC` additionally has a
stale count slot and is in the escape state; that case is shown natively in
`verification/native`, test `params_equality_observes_stale_storage`.) -/
def parserStale : Parser Unit :=
  { parser0 () with params := { params0 with params := (Array.repeat 32#usize 0#u16).set 0#usize 5#u16 } }

theorem parserStale_abs : Abs parserStale (initModel ()) := by
  have h := parser0_abs ()
  obtain ⟨h1, h2, h3, h4, h5, ⟨⟨r1, r2, r3, r4, r5⟩, o2, o3⟩, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ⟨⟨r1, r2, r3, ?_, r5⟩, o2, o3⟩, h7, h8, h9, h10⟩
  simp [parserStale, parser0, params0, initModel]

theorem eqStale : Parser.eq_adapted unitAcc unitEq (parser0 ()) parserStale = ok false := by
  simp [Parser.eq_adapted, parser0, parserStale, params0,
    state.definitions.State.Insts.CoreCmpPartialEqState.eq,
    params.Params.Insts.CoreCmpPartialEqParams.eq, core.array.equality.PartialEqArray.eq,
    pure_tc_eq]

/-- V4: derived `PartialEq for Parser` distinguishes parsers with the same abstract state. -/
theorem parserEq_refuted : ¬ Parser_eq_spec := by
  intro h
  obtain ⟨r, hr, hiff⟩ := h unitAcc unitEq unitEq_decides (parser0 ()) parserStale _ _
    (parser0_abs ()) parserStale_abs
  rw [eqStale] at hr
  have hr' : r = false := by simpa using hr.symm
  subst hr'
  exact absurd (hiff.mpr rfl) (by decide)

end AnstyleParseAdaptedProofs
