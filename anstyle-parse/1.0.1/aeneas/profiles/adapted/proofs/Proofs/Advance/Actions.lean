import Proofs.Advance.Osc

/-!
# `perform_action_adapted` against `actionPure` (adapted profile)

For every action other than `BeginUtf8`, the generated `perform_action_adapted` replays calls
matching `actionPure` and returns a parser related by `Inv` to the model of `actionPure`; the
calls and the returned parser do not depend on the performer value (`AOk`). Call-free
actions are reduced to a `Unit` performer (`callfree`).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace AnstyleParseAdaptedProofs

section
variable {C P K : Type} (acc : CharAccumulator C) (perf : Perform P) (bc : ByteCharAdapted K)

theorem inter_index (arr : Array Std.U8 2#usize) (idx : Std.Usize) (l : List Nat)
    (hidx : idx.val = l.length) (hlen : l.length ≤ 2)
    (htake : (arr.val.take l.length).map (·.val) = l) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) arr { «end» := idx } = ok s ∧
      bytesOf s = l := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by simp [Array.to_slice]; omega)]
  refine ⟨_, rfl, ?_⟩
  simp [bytesOf, Array.to_slice, List.slice, hidx, htake]

theorem intermediates_eq (p : Parser C) (m : Model C) (h : Inv p m) :
    ∃ s, Parser.impl.intermediates acc p = ok s ∧ bytesOf s = m.intermediates := by
  obtain ⟨hidx, hlen, htake, -⟩ := h
  exact inter_index p.intermediates p.intermediate_idx m.intermediates hidx hlen htake

theorem act_nop (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .Nop b = Run perf x [] p := by
  rw [run_nil]; rfl

theorem act_ignore (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .Ignore b = Run perf x [] p := by
  rw [run_nil]; rfl

theorem act_print (hbc : ByteCharIsCast bc) (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .Print b =
      Run perf x [.print (Char.ofNat b.val)] p := by
  rw [run_single]
  simp only [Parser.perform_action_adapted, hbc b, bind_tc_ok, bind_ok, ActualCall.run]

theorem act_execute (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .Execute b = Run perf x [.execute b] p := by
  rw [run_single]; rfl

theorem act_put (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .Put b = Run perf x [.put b] p := by
  rw [run_single]; rfl

theorem act_unhook (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .Unhook b = Run perf x [.unhook] p := by
  rw [run_single]; rfl

theorem act_esc (p : Parser C) (m : Model C) (b : Std.U8) (h : Inv p m) :
    ∃ s, bytesOf s = m.intermediates ∧ ∀ x,
      Parser.perform_action_adapted acc perf bc p x .EscDispatch b =
        Run perf x [.escDispatch s p.ignoring b] p := by
  obtain ⟨s, hs, hb⟩ := intermediates_eq acc p m h
  refine ⟨s, hb, fun x => ?_⟩
  rw [run_single]
  simp only [Parser.perform_action_adapted, hs, bind_tc_ok, bind_ok, ActualCall.run]

/-- Postcondition of one action: replays calls matching `cs'` and returns a parser related
to `m'` by `Inv`, without changing the parser state. -/
def AOk1 (x : P) (res : Result (Parser C × P)) (p : Parser C) (cs' : List Call) (m' : Model C) :
    Prop :=
  ∃ cs p', res = Run perf x cs p' ∧ AllMatch cs cs' ∧ Inv p' m' ∧ p'.state = p.state

/-- Uniform version of `AOk1`: the calls and the returned parser do not depend on the
performer value. -/
def AOk (res : P → Result (Parser C × P)) (p : Parser C) (cs' : List Call) (m' : Model C) :
    Prop :=
  ∃ cs p', (∀ x, res x = Run perf x cs p') ∧ AllMatch cs cs' ∧ Inv p' m' ∧ p'.state = p.state

theorem aok_of_spec (x : P) (res : Result (Parser C × P)) (p : Parser C) (m' : Model C)
    (h : res ⦃ r => r.2 = x ∧ Inv r.1 m' ∧ r.1.state = p.state ⦄) : AOk1 perf x res p [] m' := by
  obtain ⟨⟨p', y⟩, hr, rfl, hi, hs⟩ := ok_of_spec h
  exact ⟨[], p', by rw [hr, run_nil], trivial, hi, hs⟩

theorem act_collect (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (h : Inv p m) :
    AOk1 perf x (Parser.perform_action_adapted acc perf bc p x .Collect b) p []
      (if m.intermediates.length = 2 then { m with ignoring := true }
       else { m with intermediates := m.intermediates ++ [b.val] }) := by
  apply aok_of_spec
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  simp only [Parser.perform_action_adapted, MAX_INTERMEDIATES]
  by_cases h2 : m.intermediates.length = 2
  · have : p.intermediate_idx = 2#usize := by rw [UScalar.eq_equiv]; simp [hidx, h2]
    simp only [this, if_true, h2]
    exact (spec_ok _).mpr ⟨rfl, ⟨by simp [hidx, h2], hlen, htake, hpar, hparam, hosc, rfl, hutf⟩, rfl⟩
  · have : p.intermediate_idx ≠ 2#usize := by rw [ne_eq, UScalar.eq_equiv]; simp [hidx, h2]
    simp only [this, if_false, h2]
    step*
    refine ⟨?_, ?_, ?_, hpar, hparam, hosc, hign, hutf⟩
    · simp [i_post, hidx]
    · simp; omega
    · simp only [a_post, Array.set_val_eq, List.length_append, List.length_singleton, hidx]
      rw [take_set_succ _ _ _ (by simp; omega)]
      simp [htake]

theorem act_clear (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (h : Inv p m) :
    AOk1 perf x (Parser.perform_action_adapted acc perf bc p x .Clear b) p [] (clearPure m) := by
  apply aok_of_spec
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  obtain ⟨q, hq, hqo⟩ := clear_open p.params
  simp only [Parser.perform_action_adapted, hq, bind_ok, bind_tc_ok]
  exact (spec_ok _).mpr ⟨rfl, ⟨by simp [clearPure], by simp [clearPure], by simp [clearPure],
    hqo, by simp [clearPure], hosc, by simp [clearPure], hutf⟩, rfl⟩

theorem act_oscstart (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (h : Inv p m) :
    AOk1 perf x (Parser.perform_action_adapted acc perf bc p x .OscStart b) p [] (oscStartPure m) := by
  apply aok_of_spec
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  simp only [Parser.perform_action_adapted]
  refine (spec_ok _).mpr ⟨rfl, ⟨hidx, hlen, htake, hpar, hparam, ?_, hign, hutf⟩, rfl⟩
  refine ⟨by simp [oscStartPure], by simp [oscStartPure], by simp [oscStartPure], ?_⟩
  intro i f hf; simp [oscStartPure] at hf

theorem satadd_val (a c : Std.U16) :
    (core.num.U16.saturating_add a c).val = min 65535 (a.val + c.val) := by
  simp only [core.num.U16.saturating_add, UScalar.saturating_add]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have h1 : UScalar.max UScalarTy.U16 = 65535 := by simp; scalar_tac
  have h2 : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
  rw [h1, h2]
  apply Nat.mod_eq_of_lt
  omega

theorem sat_digit (q : Std.U16) (d : Nat) (hd : d < 256) (r : Std.U16)
    (hr : r.val = min 65535 ((if q.val > 6553 then 65535 else q.val * 10) + d)) :
    r.val = satDecimal q.val d := by
  rw [hr, satDecimal]
  split <;> omega

theorem act_param (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (h : Inv p m)
    (hb : 0x30 ≤ b.val) :
    AOk1 perf x (Parser.perform_action_adapted acc perf bc p x .Param b) p []
      (if totalValues m.groups = 32 then { m with ignoring := true }
       else if b.val = 0x3b then { closeValue m with param := 0 }
       else if b.val = 0x3a then { extendValue m with param := 0 }
       else { m with param := satDecimal m.param (b.val - 0x30) }) := by
  apply aok_of_spec
  have hinv := h
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  simp only [Parser.perform_action_adapted, is_full_eq p.params m.groups hpar.1, bind_ok, bind_tc_ok]
  by_cases hf : totalValues m.groups = 32
  · simp only [hf, decide_true, if_true]
    exact (spec_ok _).mpr ⟨rfl, ⟨hidx, hlen, htake, hpar, hparam, hosc, rfl, hutf⟩, rfl⟩
  have hl : p.params.len.val < 32 := by have := hpar.1.2.1; have := hpar.1.2.2.1; omega
  simp only [hf, decide_false, Bool.false_eq_true, if_false]
  by_cases h59 : b.val = 0x3b
  · have : b = 59#u8 := by rw [UScalar.eq_equiv]; simpa using h59
    simp only [this, if_true, h59]
    obtain ⟨q, hq, hqo⟩ := ok_of_spec (push_ok p.params m.groups m.openLen p.param hpar hl)
    simp only [hq, bind_ok, bind_tc_ok]
    exact (spec_ok _).mpr ⟨rfl, ⟨hidx, hlen, htake, by simpa [closeValue, newGroups, hparam] using hqo,
      by simp [closeValue], hosc, hign, hutf⟩, rfl⟩
  have hne59 : b ≠ 59#u8 := by rw [ne_eq, UScalar.eq_equiv]; simpa using h59
  simp only [hne59, if_false, h59]
  by_cases h58 : b.val = 0x3a
  · have : b = 58#u8 := by rw [UScalar.eq_equiv]; simpa using h58
    simp only [this, if_true, h58]
    obtain ⟨q, hq, hqo⟩ := ok_of_spec (extend_ok p.params m.groups m.openLen p.param hpar hl)
    simp only [hq, bind_ok, bind_tc_ok]
    exact (spec_ok _).mpr ⟨rfl, ⟨hidx, hlen, htake, by simpa [extendValue, newGroups, hparam] using hqo,
      by simp [extendValue], hosc, hign, hutf⟩, rfl⟩
  have hne58 : b ≠ 58#u8 := by rw [ne_eq, UScalar.eq_equiv]; simpa using h58
  simp only [hne58, if_false, h58]
  step*
  have hiv : i.val = 6553 := by rw [i_post]; rfl
  have hfin : ∀ (i1 : Std.U16), i1.val = (if p.param.val > 6553 then 65535 else p.param.val * 10) →
      (do
        let i2 ← b - 48#u8
        let i3 ← lift (UScalar.cast UScalarTy.U16 i2)
        let i4 ← lift (core.num.U16.saturating_add i1 i3)
        ok ({ p with param := i4 }, x) : Result (Parser C × P)) ⦃ r => r.2 = x ∧
      Inv r.1 { m with param := satDecimal m.param (b.val - 48) } ∧ r.1.state = p.state ⦄ := by
    intro i1 hi1
    step*
    simp only [lift, bind_ok, bind_tc_ok]
    refine (spec_ok _).mpr ⟨rfl, ⟨hidx, hlen, htake, hpar, ?_, hosc, hign, hutf⟩, rfl⟩
    simp only
    rw [← hparam]
    have hi3 : i3.val = b.val - 48 := by
      rw [i3_post, UScalar.cast_val_eq, i2_post]; apply Nat.mod_eq_of_lt; scalar_tac
    apply sat_digit _ _ (by scalar_tac)
    rw [satadd_val, hi3, hi1]
  by_cases hgt : p.param.val > 6553
  · have : p.param > i := by scalar_tac
    simp only [this, if_true, bind_ok, bind_tc_ok]
    exact hfin _ (by simp [hgt]; rfl)
  · have : ¬ p.param > i := by scalar_tac
    simp only [this, if_false]
    step as ⟨i1, i1_post⟩
    exact hfin _ (by simp [hgt, i1_post])

theorem act_csi (p : Parser C) (m : Model C) (b : Std.U8) (h : Inv p m) :
    AOk perf (fun x => Parser.perform_action_adapted acc perf bc p x .CsiDispatch b) p
      [.csiDispatch (finishParams m).groups (finishParams m).intermediates
        (finishParams m).ignoring b.val] (finishParams m) := by
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  obtain ⟨s, hs, hbs⟩ := inter_index p.intermediates p.intermediate_idx m.intermediates hidx hlen htake
  simp only [Parser.perform_action_adapted, is_full_eq p.params m.groups hpar.1, bind_ok, bind_tc_ok,
    Parser.impl.params, Parser.impl.intermediates, hs]
  by_cases hf : totalValues m.groups = 32
  · simp only [hf, decide_true, if_true, bind_ok, bind_tc_ok]
    have hfm : finishParams m = { m with ignoring := true } := by simp [finishParams, hf]
    rw [hfm]
    refine ⟨[.csiDispatch p.params s true b], { p with ignoring := true }, fun x => by rw [run_single]; rfl,
      ⟨⟨hpar.1, hbs, rfl, rfl⟩, trivial⟩, ⟨hidx, hlen, htake, hpar, hparam, hosc, rfl, hutf⟩, rfl⟩
  · have hl : p.params.len.val < 32 := by have := hpar.1.2.1; have := hpar.1.2.2.1; omega
    obtain ⟨q, hq, hqo⟩ := ok_of_spec (push_ok p.params m.groups m.openLen p.param hpar hl)
    simp only [hf, decide_false, Bool.false_eq_true, if_false, hq, bind_ok, bind_tc_ok]
    have hfm : finishParams m = closeValue m := by simp [finishParams, hf]
    rw [hfm]
    refine ⟨[.csiDispatch q s p.ignoring b], { p with params := q }, fun x => by rw [run_single]; rfl,
      ⟨⟨?_, hbs, hign, rfl⟩, trivial⟩, ?_, rfl⟩
    · simpa [closeValue, newGroups, hparam] using hqo.1
    · exact ⟨hidx, hlen, htake, by simpa [closeValue, newGroups, hparam] using hqo, hparam, hosc,
        hign, hutf⟩

theorem act_hook (p : Parser C) (m : Model C) (b : Std.U8) (h : Inv p m) :
    AOk perf (fun x => Parser.perform_action_adapted acc perf bc p x .Hook b) p
      (hookPure m b.val).1 (hookPure m b.val).2 := by
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  obtain ⟨s, hs, hbs⟩ := inter_index p.intermediates p.intermediate_idx m.intermediates hidx hlen htake
  simp only [Parser.perform_action_adapted, is_full_eq p.params m.groups hpar.1, bind_ok, bind_tc_ok,
    Parser.impl.params, Parser.impl.intermediates, hs, hookPure]
  by_cases hf : totalValues m.groups = 32
  · simp only [hf, decide_true, if_true, bind_ok, bind_tc_ok]
    have hfm : finishParams m = { m with ignoring := true } := by simp [finishParams, hf]
    rw [hfm]
    refine ⟨[.hook p.params s true b], { p with ignoring := true }, fun x => by rw [run_single]; rfl,
      ⟨⟨hpar.1, hbs, rfl, rfl⟩, trivial⟩, ⟨hidx, hlen, htake, hpar, hparam, hosc, rfl, hutf⟩, rfl⟩
  · have hl : p.params.len.val < 32 := by have := hpar.1.2.1; have := hpar.1.2.2.1; omega
    obtain ⟨q, hq, hqo⟩ := ok_of_spec (push_ok p.params m.groups m.openLen p.param hpar hl)
    simp only [hf, decide_false, Bool.false_eq_true, if_false, hq, bind_ok, bind_tc_ok]
    have hfm : finishParams m = closeValue m := by simp [finishParams, hf]
    rw [hfm]
    refine ⟨[.hook q s p.ignoring b], { p with params := q }, fun x => by rw [run_single]; rfl,
      ⟨⟨?_, hbs, hign, rfl⟩, trivial⟩, ?_, rfl⟩
    · simpa [closeValue, newGroups, hparam] using hqo.1
    · exact ⟨hidx, hlen, htake, by simpa [closeValue, newGroups, hparam] using hqo, hparam, hosc,
        hign, hutf⟩

/-- The field-closing step of `OscEnd`, as generated. -/
def oscCloseGen (p : Parser C) : Result ((Array (Std.Usize × Std.Usize) 16#usize) × Std.Usize) :=
  let idx := alloc.vec.Vec.len p.osc_raw
  match p.osc_num_params.val with
  | 16 => ok (p.osc_params, p.osc_num_params)
  | 0 =>
    do
    let a1 ← Array.update p.osc_params p.osc_num_params (0#usize, idx)
    let i1 ← p.osc_num_params + 1#usize
    ok (a1, i1)
  | _ =>
    do
    let i1 ← p.osc_num_params - 1#usize
    let (_, begin) ← Array.index_usize p.osc_params i1
    let a1 ← Array.update p.osc_params p.osc_num_params (begin, idx)
    let i2 ← p.osc_num_params + 1#usize
    ok (a1, i2)

theorem pa_oscend (p : Parser C) (x : P) (b : Std.U8) :
    Parser.perform_action_adapted acc perf bc p x .OscEnd b = (do
      let r ← oscCloseGen p
      let performer1 ← Parser.osc_dispatch_adapted acc perf
        { p with osc_params := r.1, osc_num_params := r.2 } x b
      ok ({ p with osc_params := r.1, osc_num_params := r.2 }, performer1)) := rfl

theorem oscclose_spec (p : Parser C) (fields : List (List Nat)) (cur : List Nat)
    (h : OscRepr p fields cur) :
    oscCloseGen p ⦃ r => OscRepr { p with osc_params := r.1, osc_num_params := r.2 }
      (if fields.length < 16 then fields ++ [cur] else fields)
      (if fields.length < 16 then [] else cur) ⦄ := by
  have hn := h.1
  have h16 := h.2.1
  unfold oscCloseGen
  split
  · rename_i heq
    have : ¬ fields.length < 16 := by omega
    simp only [this, if_false]
    exact (spec_ok _).mpr h
  · rename_i heq
    have hroom : fields.length < 16 := by omega
    simp only [hroom, if_true]
    step*
    refine oscrepr_close p fields cur h hroom a1 i1 0#usize p.osc_raw.len ?_ ?_ ?_ ?_
    · have : fields = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this, totalValues]
    · simp
    · rw [a1_post, Array.set_val_eq]; congr 1
    · scalar_tac
  · rename_i h16' h0'
    have hroom : fields.length < 16 := by
      rcases Nat.lt_or_ge fields.length 16 with hh | hh
      · exact hh
      · exact absurd (by omega : p.osc_num_params.val = 16) h16'
    simp only [hroom, if_true]
    obtain ⟨e, he, hev⟩ := osc_begin p fields cur h (by
      rcases Nat.eq_zero_or_pos fields.length with hh | hh
      · exact absurd (by omega : p.osc_num_params.val = 0) h0'
      · exact hh)
    step*
    have hb : begin = e.2 := by
      have h1 : i1.val = fields.length - 1 := by scalar_tac
      have h2 := congrArg Prod.snd __post
      simp only at h2
      rw [h2]
      have h3 : (p.osc_params.val)[i1.val]? = some e := by rw [h1]; exact he
      rw [List.getElem?_eq_getElem (by scalar_tac)] at h3
      simp only [Option.some.injEq] at h3
      rw [h3]
    refine oscrepr_close p fields cur h hroom a1 i2 begin p.osc_raw.len ?_ ?_ ?_ ?_
    · rw [hb, hev]
    · simp
    · rw [a1_post, Array.set_val_eq]; congr 1
    · scalar_tac

theorem bell_eq (b : Std.U8) : decide (b = 7#u8) = decide (b.val = 0x07) := by
  simp only [UScalar.eq_equiv]; rfl

theorem act_oscend (p : Parser C) (m : Model C) (b : Std.U8) (h : Inv p m) :
    AOk perf (fun x => Parser.perform_action_adapted acc perf bc p x .OscEnd b) p
      (oscEndPure m b.val).1 (oscEndPure m b.val).2 := by
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  simp only [pa_oscend]
  obtain ⟨⟨a, i⟩, hc, hrep⟩ := ok_of_spec (oscclose_spec p m.oscFields m.oscCur hosc)
  simp only [hc, bind_ok, bind_tc_ok]
  obtain ⟨fs, hfs, hd⟩ := osc_dispatch_eq acc perf _ _ _ hrep
  simp only [hd]
  refine ⟨[.oscDispatch fs (decide (b = 7#u8))], { p with osc_params := a, osc_num_params := i },
    fun x => by rw [run_single]; rfl, ⟨⟨?_, bell_eq b⟩, trivial⟩, ?_, rfl⟩
  · rw [hfs]; simp [oscEndPure]
  · refine ⟨hidx, hlen, htake, hpar, hparam, ?_, hign, hutf⟩
    simpa [oscEndPure] using hrep

theorem pa_oscput_semi (p : Parser C) (x : P) (b : Std.U8) (hb : b = 59#u8) :
    Parser.perform_action_adapted acc perf bc p x .OscPut b = (do
      let r ← oscCloseGen p
      ok ({ p with osc_params := r.1, osc_num_params := r.2 }, x)) := by
  simp only [Parser.perform_action_adapted, hb, if_true, oscCloseGen]
  split <;> split <;> simp_all
  congr 1; funext i; congr 1; funext pr
  obtain ⟨_, bg⟩ := pr
  simp

theorem act_oscput (p : Parser C) (m : Model C) (x : P) (b : Std.U8) (h : Inv p m)
    (hraw : p.osc_raw.val.length < Usize.max) :
    AOk1 perf x (Parser.perform_action_adapted acc perf bc p x .OscPut b) p []
      (if b.val = 0x3b then
        (if m.oscFields.length < 16 then
          { m with oscFields := m.oscFields ++ [m.oscCur], oscCur := [] } else m)
       else { m with oscCur := m.oscCur ++ [b.val] }) := by
  apply aok_of_spec
  obtain ⟨hidx, hlen, htake, hpar, hparam, hosc, hign, hutf⟩ := h
  by_cases h59 : b.val = 0x3b
  · have hb : b = 59#u8 := by rw [UScalar.eq_equiv]; simpa using h59
    simp only [h59, if_true]
    rw [pa_oscput_semi acc perf bc p x b hb]
    obtain ⟨⟨a, i⟩, hc, hrep⟩ := ok_of_spec (oscclose_spec p m.oscFields m.oscCur hosc)
    simp only [hc, bind_ok, bind_tc_ok]
    refine (spec_ok _).mpr ⟨rfl, ?_, rfl⟩
    by_cases hroom : m.oscFields.length < 16
    · simp only [hroom, if_true] at hrep ⊢
      exact ⟨hidx, hlen, htake, hpar, hparam, hrep, hign, hutf⟩
    · simp only [hroom, if_false] at hrep ⊢
      exact ⟨hidx, hlen, htake, hpar, hparam, hrep, hign, hutf⟩
  · have hb : b ≠ 59#u8 := by rw [ne_eq, UScalar.eq_equiv]; simpa using h59
    simp only [h59, if_false, Parser.perform_action_adapted, hb]
    step*
    refine ⟨hidx, hlen, htake, hpar, hparam, ?_, hign, hutf⟩
    obtain ⟨hn, h16, hr, hp⟩ := hosc
    exact ⟨hn, h16, by simp [v_post, hr], hp⟩

/-- A performer on `Unit` whose methods do nothing. -/
def unitPerf : Perform Unit :=
  { print := fun _ _ => ok (), execute := fun _ _ => ok (), hook := fun _ _ _ _ _ => ok (),
    put := fun _ _ => ok (), unhook := fun _ => ok (), osc_dispatch := fun _ _ _ => ok (),
    csi_dispatch := fun _ _ _ _ _ => ok (), esc_dispatch := fun _ _ _ _ => ok () }

theorem bind_ite' {α β : Type} (c : Prop) [Decidable c] (a b : Result α) (f : α → Result β) :
    (do let r ← (if c then a else b); f r) = (if c then (do let r ← a; f r) else (do let r ← b; f r)) := by
  split <;> rfl

theorem callfree (p : Parser C) (x : P) (a : Action) (b : Std.U8)
    (ha : a = .Collect ∨ a = .Clear ∨ a = .OscStart ∨ a = .Param ∨ a = .OscPut) :
    Parser.perform_action_adapted acc perf bc p x a b = (do
      let r ← Parser.perform_action_adapted acc unitPerf bc p () a b
      ok (r.1, x)) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [Parser.perform_action_adapted]
  · split <;> simp
  · simp
  · simp
  · simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
    congr 1; funext f
    split
    · simp only [bind_ok]
    split
    · simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
    split
    · simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
    simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
  · split
    · split
      · simp
      · simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
      · simp only [bind_tc_eq, Std.bind_assoc, bind_ok]
        congr 1; funext i; congr 1; funext pr
        obtain ⟨_, bg⟩ := pr
        simp
    · simp

theorem aok_callfree (a : Action)
    (ha : a = .Collect ∨ a = .Clear ∨ a = .OscStart ∨ a = .Param ∨ a = .OscPut)
    (p : Parser C) (b : Std.U8) (m' : Model C)
    (h : AOk1 unitPerf () (Parser.perform_action_adapted acc unitPerf bc p () a b) p [] m') :
    AOk perf (fun x => Parser.perform_action_adapted acc perf bc p x a b) p [] m' := by
  obtain ⟨cs, p', heq, hm, hi, hs⟩ := h
  cases cs with
  | cons _ _ => exact absurd hm (by simp [AllMatch])
  | nil =>
    refine ⟨[], p', fun x => ?_, trivial, hi, hs⟩
    show Parser.perform_action_adapted acc perf bc p x a b = _
    rw [callfree acc perf bc p x a b ha, heq, run_nil, run_nil]
    simp only [bind_tc_ok, bind_ok]

theorem action_spec (a : Action) (hbc : a = .Print → ByteCharIsCast bc) (ha : a ≠ .BeginUtf8)
    (p : Parser C) (m : Model C) (b : Std.U8) (h : Inv p m)
    (hraw : a = .OscPut → p.osc_raw.val.length < Usize.max)
    (hparam : a = .Param → 0x30 ≤ b.val) (o : Option (Option Char × C)) :
    AOk perf (fun x => Parser.perform_action_adapted acc perf bc p x a b) p
      (actionPure m a b.val o).1 (actionPure m a b.val o).2.1 ∧
    (actionPure m a b.val o).2.2 = false ∧ (actionPure m a b.val o).2.1.state = m.state := by
  cases a
  case Nop => exact ⟨⟨[], p, fun x => act_nop acc perf bc p x b, trivial, h, rfl⟩, rfl, rfl⟩
  case Ignore => exact ⟨⟨[], p, fun x => act_ignore acc perf bc p x b, trivial, h, rfl⟩, rfl, rfl⟩
  case Print =>
    exact ⟨⟨_, p, fun x => act_print acc perf bc (hbc rfl) p x b, ⟨rfl, trivial⟩, h, rfl⟩, rfl, rfl⟩
  case Execute =>
    exact ⟨⟨_, p, fun x => act_execute acc perf bc p x b, ⟨rfl, trivial⟩, h, rfl⟩, rfl, rfl⟩
  case Put =>
    exact ⟨⟨_, p, fun x => act_put acc perf bc p x b, ⟨rfl, trivial⟩, h, rfl⟩, rfl, rfl⟩
  case Unhook =>
    exact ⟨⟨_, p, fun x => act_unhook acc perf bc p x b, ⟨trivial, trivial⟩, h, rfl⟩, rfl, rfl⟩
  case EscDispatch =>
    obtain ⟨s, hs, heq⟩ := act_esc acc perf bc p m b h
    exact ⟨⟨_, p, heq, ⟨⟨hs, h.2.2.2.2.2.2.1, rfl⟩, trivial⟩, h, rfl⟩, rfl, rfl⟩
  case CsiDispatch => exact ⟨act_csi acc perf bc p m b h, rfl, by simp [actionPure, finishParams, closeValue]; split <;> rfl⟩
  case Hook => exact ⟨act_hook acc perf bc p m b h, rfl, by simp [actionPure, hookPure, finishParams, closeValue]; split <;> rfl⟩
  case OscEnd => exact ⟨act_oscend acc perf bc p m b h, rfl, rfl⟩
  case BeginUtf8 => exact absurd rfl ha
  case Clear =>
    exact ⟨aok_callfree acc perf bc _ (by simp) p b _ (act_clear acc unitPerf bc p m () b h), rfl, rfl⟩
  case OscStart =>
    exact ⟨aok_callfree acc perf bc _ (by simp) p b _ (act_oscstart acc unitPerf bc p m () b h),
      rfl, rfl⟩
  case Collect =>
    have := aok_callfree acc perf bc _ (by simp) p b _ (act_collect acc unitPerf bc p m () b h)
    by_cases hc : m.intermediates.length = 2 <;> simp only [actionPure, hc, if_true, if_false] at this ⊢ <;>
      first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this
  case Param =>
    have := aok_callfree acc perf bc _ (by simp) p b _
      (act_param acc unitPerf bc p m () b h (hparam rfl))
    by_cases h1 : totalValues m.groups = 32
    · simp only [actionPure, h1, if_true] at this ⊢; first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this
    by_cases h2 : b.val = 0x3b
    · simp only [actionPure, h1, h2, if_true, if_false] at this ⊢; first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this
    by_cases h3 : b.val = 0x3a
    · simp only [actionPure, h1, h2, h3, if_true, if_false] at this ⊢; first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this
    simp only [actionPure, h1, h2, h3, if_false] at this ⊢; first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this
  case OscPut =>
    have := aok_callfree acc perf bc _ (by simp) p b _
      (act_oscput acc unitPerf bc p m () b h (hraw rfl))
    by_cases h1 : b.val = 0x3b
    · by_cases h2 : m.oscFields.length < 16
      · simp only [actionPure, h1, h2, if_true] at this ⊢; first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this
      · simp only [actionPure, h1, h2, if_true, if_false] at this ⊢; first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this
    · simp only [actionPure, h1, if_false] at this ⊢; first | exact ⟨this, rfl, rfl⟩ | exact ⟨this, trivial, trivial⟩ | exact ⟨this, trivial, rfl⟩ | exact this

end
end AnstyleParseAdaptedProofs
