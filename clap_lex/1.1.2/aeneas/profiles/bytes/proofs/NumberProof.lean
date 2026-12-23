import Bytes

open Aeneas Aeneas.Std Result ControlFlow
open clap_lex.byte_core

namespace ClapLex.NumberProof

def Digit (byte : U8) : Prop := 48#u8 ≤ byte ∧ byte ≤ 57#u8

def Digits (bytes : List U8) : Prop := ∀ byte ∈ bytes, Digit byte

def ExponentMarker (byte : U8) : Prop := byte = 101#u8 ∨ byte = 69#u8

private instance (byte : U8) : Decidable (Digit byte) := by
  unfold Digit
  infer_instance

private instance (byte : U8) : Decidable (ExponentMarker byte) := by
  unfold ExponentMarker
  infer_instance

private def NonemptyDigits (bytes : List U8) : Prop := bytes ≠ [] ∧ Digits bytes

private def ExponentPart : List U8 → Prop
  | [] => True
  | marker :: bytes => ExponentMarker marker ∧ NonemptyDigits bytes

private def WithDigits (tailLanguage : List U8 → Prop) (bytes : List U8) : Prop :=
  ∃ digits tail, bytes = digits ++ tail ∧ Digits digits ∧ tailLanguage tail

private def FractionTail : List U8 → Prop := WithDigits ExponentPart

private def FractionOrExponent : List U8 → Prop
  | [] => True
  | marker :: bytes =>
    (marker = 46#u8 ∧ FractionTail bytes) ∨
    (ExponentMarker marker ∧ NonemptyDigits bytes)

private def WholeTail : List U8 → Prop := WithDigits FractionOrExponent

/-- The empty input or an ASCII digit run, optional fraction, and optional exponent. -/
def NumberLanguage : List U8 → Prop
  | [] => True
  | byte :: bytes => Digit byte ∧ WholeTail bytes

def NegativeNumberLanguage : List U8 → Prop
  | [] => False
  | byte :: bytes => byte = 45#u8 ∧ NumberLanguage bytes

private theorem digits_cons (byte : U8) (bytes : List U8) :
    Digits (byte :: bytes) ↔ Digit byte ∧ Digits bytes := by
  simp [Digits, forall_eq_or_imp]

private theorem withDigits_nil (language : List U8 → Prop) :
    WithDigits language [] ↔ language [] := by
  constructor
  · rintro ⟨digits, tail, h, _, htail⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact htail
  · intro h
    exact ⟨[], [], rfl, by simp [Digits], h⟩

private theorem withDigits_cons (language : List U8 → Prop) (byte : U8) (bytes : List U8) :
    WithDigits language (byte :: bytes) ↔
      (Digit byte ∧ WithDigits language bytes) ∨ language (byte :: bytes) := by
  constructor
  · rintro ⟨digits, tail, h, hdigits, htail⟩
    cases digits with
    | nil =>
      right
      simpa [h] using htail
    | cons first rest =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hfirst, hrest⟩ := (digits_cons _ _).mp hdigits
      exact Or.inl ⟨hfirst, rest, tail, h, hrest, htail⟩
  · rintro (⟨hbyte, rest, tail, h, hrest, htail⟩ | h)
    · exact ⟨byte :: rest, tail, congrArg (byte :: ·) h,
        (digits_cons _ _).mpr ⟨hbyte, hrest⟩, htail⟩
    · exact ⟨[], byte :: bytes, rfl, by simp [Digits], h⟩

private inductive Phase where
  | start
  | whole
  | fraction
  | exponentFirst
  | exponentRest

private def Phase.language : Phase → List U8 → Prop
  | .start => NumberLanguage
  | .whole => WholeTail
  | .fraction => FractionTail
  | .exponentFirst => NonemptyDigits
  | .exponentRest => Digits

private def Phase.acceptsEnd : Phase → Bool
  | .exponentFirst => false
  | _ => true

private theorem phase_end (phase : Phase) :
    phase.acceptsEnd = true ↔ phase.language [] := by
  cases phase <;> simp [Phase.acceptsEnd, Phase.language, NumberLanguage,
    WholeTail, FractionTail, withDigits_nil, FractionOrExponent,
    ExponentPart, NonemptyDigits, Digits]

private theorem phase_whole (byte : U8) (bytes : List U8) :
    Phase.whole.language (byte :: bytes) ↔
      (Digit byte ∧ Phase.whole.language bytes) ∨
      (byte = 46#u8 ∧ Phase.fraction.language bytes) ∨
      (ExponentMarker byte ∧ Phase.exponentFirst.language bytes) := by
  exact withDigits_cons FractionOrExponent byte bytes

private theorem phase_fraction (byte : U8) (bytes : List U8) :
    Phase.fraction.language (byte :: bytes) ↔
      (Digit byte ∧ Phase.fraction.language bytes) ∨
      (ExponentMarker byte ∧ Phase.exponentFirst.language bytes) := by
  exact withDigits_cons ExponentPart byte bytes

private theorem phase_exponentFirst (byte : U8) (bytes : List U8) :
    Phase.exponentFirst.language (byte :: bytes) ↔
      Digit byte ∧ Phase.exponentRest.language bytes := by
  simp [Phase.language, NonemptyDigits, digits_cons]

private abbrev EnumeratedBytes :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U8)

private abbrev LoopState := EnumeratedBytes × Bool × Option Usize

private def nextByte (iter : EnumeratedBytes) :=
  core.iter.adapters.enumerate.IteratorEnumerate.next
    (core.iter.traits.iterator.IteratorSliceIter U8) iter

private def stepByte (iter : EnumeratedBytes) (i : Usize) (byte : U8)
    (dot : Bool) (exp : Option Usize) : ControlFlow LoopState Bool :=
  if Digit byte then
    cont (iter, dot, exp)
  else if byte = 46#u8 then
    if dot = false ∧ exp = none ∧ i > 0#usize then
      cont (iter, true, exp)
    else done false
  else if ExponentMarker byte then
    if exp = none ∧ i > 0#usize then
      cont (iter, dot, some i)
    else done false
  else done false

private theorem patternByte_val (n : Nat) :
    ((BitVec.ofNat 8 n)#uscalar : U8).val = n % 256 := rfl

private theorem body_some (arg : Slice U8) (it next : EnumeratedBytes)
    (byte : U8) (dot : Bool) (exp : Option Usize)
    (hnext : nextByte it = ok (some (it.count, byte), next)) :
    is_number_loop.body arg it dot exp = ok (stepByte next it.count byte dot exp) := by
  unfold is_number_loop.body
  unfold nextByte at hnext
  rw [hnext]
  simp only [bind_ok]
  by_cases hlo : 48 ≤ byte.val
  · by_cases hhi : byte.val ≤ 57
    · simp [hlo, hhi, stepByte, Digit]
    · simp [hlo, hhi, stepByte, Digit]
      split <;> simp_all [ExponentMarker, UScalar.eq_equiv, patternByte_val]
      all_goals split_ifs <;> simp_all
  · simp [hlo, stepByte, Digit]
    split <;> simp_all [ExponentMarker, UScalar.eq_equiv, patternByte_val]
    all_goals split_ifs <;> simp_all

private def Phase.matches : Phase → Nat → Bool → Option Usize → Prop
  | .start, count, dot, exp => count = 0 ∧ dot = false ∧ exp = none
  | .whole, count, dot, exp => 0 < count ∧ dot = false ∧ exp = none
  | .fraction, count, dot, exp => 0 < count ∧ dot = true ∧ exp = none
  | .exponentFirst, count, _, exp =>
    ∃ marker, exp = some marker ∧ marker.val + 1 = count
  | .exponentRest, count, _, exp =>
    ∃ marker, exp = some marker ∧ marker.val + 1 < count

private theorem digit_ne_dot (byte : U8) (h : Digit byte) : byte ≠ 46#u8 := by
  rintro rfl
  simp [Digit] at h

private theorem digit_ne_exponent (byte : U8) (h : Digit byte) : ¬ ExponentMarker byte := by
  rintro (rfl | rfl) <;> simp [Digit] at h

private theorem exponent_ne_dot (byte : U8) (h : ExponentMarker byte) : byte ≠ 46#u8 := by
  rcases h with rfl | rfl <;> decide

private theorem step_language (phase : Phase) (next : EnumeratedBytes)
    (i : Usize) (dot : Bool) (exp : Option Usize) (byte : U8) (bytes : List U8)
    (hc : next.count.val = i.val + 1) (hm : phase.matches i.val dot exp) :
    match stepByte next i byte dot exp with
    | .done out => out = true ↔ phase.language (byte :: bytes)
    | .cont (iter, dot', exp') => ∃ phase' : Phase,
      phase'.matches iter.count.val dot' exp' ∧
      (phase'.language bytes ↔ phase.language (byte :: bytes)) := by
  by_cases hd : Digit byte
  · have hdot := digit_ne_dot byte hd
    have hexp := digit_ne_exponent byte hd
    simp only [stepByte, ite_eq_left hd]
    cases phase with
    | start =>
      obtain ⟨_, rfl, rfl⟩ := hm
      exact ⟨.whole, ⟨by omega, rfl, rfl⟩, by simp [Phase.language, NumberLanguage, hd]⟩
    | whole =>
      obtain ⟨_, rfl, rfl⟩ := hm
      exact ⟨.whole, ⟨by omega, rfl, rfl⟩, by simp [phase_whole, hd, hdot, hexp]⟩
    | fraction =>
      obtain ⟨_, rfl, rfl⟩ := hm
      exact ⟨.fraction, ⟨by omega, rfl, rfl⟩, by simp [phase_fraction, hd, hexp]⟩
    | exponentFirst =>
      obtain ⟨marker, rfl, hmarker⟩ := hm
      exact ⟨.exponentRest, ⟨marker, rfl, by omega⟩, by simp [phase_exponentFirst, hd]⟩
    | exponentRest =>
      obtain ⟨marker, rfl, hmarker⟩ := hm
      exact ⟨.exponentRest, ⟨marker, rfl, by omega⟩, by simp [Phase.language, digits_cons, hd]⟩
  · by_cases hdot : byte = 46#u8
    · have hexp : ¬ ExponentMarker byte := by
        intro he
        exact exponent_ne_dot byte he hdot
      subst byte
      cases phase with
      | start =>
        obtain ⟨hi, rfl, rfl⟩ := hm
        simp [stepByte, hd, hi, Phase.language, NumberLanguage]
      | whole =>
        obtain ⟨hi, rfl, rfl⟩ := hm
        simp [stepByte, hd, hi, phase_whole, hexp]
        exact ⟨.fraction, ⟨by omega, rfl, rfl⟩, Iff.rfl⟩
      | fraction =>
        obtain ⟨_, rfl, rfl⟩ := hm
        simp [stepByte, hd, phase_fraction, hexp]
      | exponentFirst =>
        obtain ⟨marker, rfl, _⟩ := hm
        simp [stepByte, hd, phase_exponentFirst]
      | exponentRest =>
        obtain ⟨marker, rfl, _⟩ := hm
        simp [stepByte, hd, Phase.language, digits_cons]
    · by_cases hexp : ExponentMarker byte
      · cases phase with
        | start =>
          obtain ⟨hi, rfl, rfl⟩ := hm
          simp [stepByte, hd, hdot, hexp, hi, Phase.language, NumberLanguage]
        | whole =>
          obtain ⟨hi, rfl, rfl⟩ := hm
          simp [stepByte, hd, hdot, hexp, hi, phase_whole]
          exact ⟨.exponentFirst, ⟨i, rfl, hc.symm⟩, Iff.rfl⟩
        | fraction =>
          obtain ⟨hi, rfl, rfl⟩ := hm
          simp [stepByte, hd, hdot, hexp, hi, phase_fraction]
          exact ⟨.exponentFirst, ⟨i, rfl, hc.symm⟩, Iff.rfl⟩
        | exponentFirst =>
          obtain ⟨marker, rfl, _⟩ := hm
          simp [stepByte, hd, hdot, hexp, phase_exponentFirst]
        | exponentRest =>
          obtain ⟨marker, rfl, _⟩ := hm
          simp [stepByte, hd, hdot, hexp, Phase.language, digits_cons]
      · cases phase <;>
          (try simp only [phase_whole, phase_fraction, phase_exponentFirst]) <;>
          simp [stepByte, hd, hdot, hexp, Phase.language, NumberLanguage, digits_cons]

unseal Result in
private theorem total {α : Type} {result : Result α} {post : α → Prop}
    (h : WP.spec result post) : ∃ out, result = ok out ∧ post out := by
  cases result using Aeneas.Data.Coinductive.ITree.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp h⟩
  | div => exact (WP.spec_div.mp h).elim
  | vis error rest => exact ((WP.spec_vis error rest).mp h).elim

private theorem next_some (arg : Slice U8) (it : EnumeratedBytes) (byte : U8)
    (bytes : List U8) (hs : it.iter.slice = arg) (hi : it.iter.i = it.count.val)
    (hd : arg.val.drop it.iter.i = byte :: bytes) :
    ∃ next, nextByte it = ok (some (it.count, byte), next) ∧
      next.iter.slice = arg ∧ next.iter.i = it.iter.i + 1 ∧
      next.count.val = it.count.val + 1 ∧ next.iter.i ≤ arg.val.length ∧
      arg.val.drop next.iter.i = bytes := by
  have hlt : it.iter.i < arg.val.length := by
    have hlength := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at hlength
    omega
  have hhead := (List.cons.inj ((List.drop_eq_getElem_cons hlt).symm.trans hd))
  have hinner : (core.iter.traits.iterator.IteratorSliceIter U8).next it.iter
        ⦃ p => p.1 = some byte ∧ p.2 = { it.iter with i := it.iter.i + 1 } ⦄ := by
    simp [core.slice.iter.IteratorSliceIter.next, hs, hlt, Slice.len, WP.spec_ok, hhead.1]
  have hcount : it.count.val + 1 ≤ Usize.max := by
    have := arg.length_ineq
    omega
  have hnext := core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
    (core.iter.traits.iterator.IteratorSliceIter U8) it byte
    { it.iter with i := it.iter.i + 1 } hinner hcount
  obtain ⟨⟨opt, next⟩, heq, rfl, hiter, hcount⟩ := total hnext
  refine ⟨next, heq, ?_, ?_, hcount, ?_, ?_⟩
  · simpa [hiter] using hs
  · simp [hiter]
  · simp [hiter]; omega
  · simpa [hiter] using hhead.2

private theorem next_none (arg : Slice U8) (it : EnumeratedBytes)
    (hs : it.iter.slice = arg) (hi : arg.val.length = it.iter.i) :
    nextByte it = ok (none, it) := by
  simp [nextByte, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, hs, hi, Slice.len]

private theorem body_end (arg : Slice U8) (it : EnumeratedBytes)
    (dot : Bool) (exp : Option Usize) (phase : Phase)
    (hnext : nextByte it = ok (none, it))
    (hcount : it.count.val = arg.val.length) (hm : phase.matches it.count.val dot exp) :
    is_number_loop.body arg it dot exp = ok (done phase.acceptsEnd) := by
  unfold nextByte at hnext
  cases exp with
  | none =>
    have hend : phase.acceptsEnd = true := by
      cases phase <;> simp [Phase.acceptsEnd, Phase.matches] at hm ⊢
    simp [is_number_loop.body, hnext, hend]
  | some marker =>
    have hpos : marker.val + 1 ≤ arg.val.length := by
      cases phase <;> simp [Phase.matches] at hm
      all_goals omega
    have hsub : (1#usize : Usize).val ≤ arg.len.val := by
      change 1 ≤ arg.val.length
      omega
    obtain ⟨last, hl, hv, _⟩ := total (Usize.sub_spec hsub)
    have hlast : last.val = arg.val.length - 1 := by simpa [Slice.len] using hv
    have hend : (marker != last) = phase.acceptsEnd := by
      cases phase <;> simp [Phase.matches] at hm
      · have he : marker = last := (UScalar.eq_equiv _ _).mpr (by omega)
        simp [he, Phase.acceptsEnd]
      · have hn : marker ≠ last := by
          intro he
          have := (UScalar.eq_equiv _ _).mp he
          omega
        simp [bne_iff_ne, hn, Phase.acceptsEnd]
    simp [is_number_loop.body, hnext, hl, hend]

private theorem loop_step (arg : Slice U8) (it : EnumeratedBytes)
    (dot : Bool) (exp : Option Usize) (out : ControlFlow LoopState Bool)
    (hbody : is_number_loop.body arg it dot exp = ok out) :
    is_number_loop it arg dot exp =
      match out with
      | .done accepted => ok accepted
      | .cont (next, dot', exp') => is_number_loop next arg dot' exp' := by
  unfold is_number_loop
  rw [loop.eq_def]
  simp only [hbody, bind_ok]
  cases out with
  | done => rfl
  | cont state =>
    obtain ⟨next, dot', exp'⟩ := state
    rfl

/-- Induction on the unconsumed suffix supplies termination and the exact language. -/
private theorem loop_total (arg : Slice U8) (bytes : List U8) (it : EnumeratedBytes)
    (phase : Phase) (dot : Bool) (exp : Option Usize)
    (hs : it.iter.slice = arg) (hi : it.iter.i = it.count.val)
    (hb : it.iter.i ≤ arg.val.length) (hd : arg.val.drop it.iter.i = bytes)
    (hm : phase.matches it.count.val dot exp) :
    ∃ out, is_number_loop it arg dot exp = ok out ∧
      (out = true ↔ phase.language bytes) := by
  induction bytes generalizing it phase dot exp with
  | nil =>
    have hend := List.drop_eq_nil_iff.mp hd
    have he : arg.val.length = it.iter.i := Nat.le_antisymm hend hb
    have hnext := next_none arg it hs he
    have hbody := body_end arg it dot exp phase hnext (by omega) hm
    exact ⟨phase.acceptsEnd, loop_step arg it dot exp _ hbody, phase_end phase⟩
  | cons byte bytes ih =>
    obtain ⟨next, hn, hs', hi', hc', hb', ht⟩ := next_some arg it byte bytes hs hi hd
    have hbody := body_some arg it next byte dot exp hn
    have hstep := step_language phase next it.count dot exp byte bytes hc' hm
    cases h : stepByte next it.count byte dot exp with
    | done accepted =>
      rw [h] at hbody hstep
      have hloop := loop_step arg it dot exp _ hbody
      exact ⟨accepted, hloop, hstep⟩
    | cont state =>
      obtain ⟨iter', dot', exp'⟩ := state
      rw [h] at hbody hstep
      have hloop := loop_step arg it dot exp _ hbody
      obtain ⟨phase', hm', hlang⟩ := hstep
      have hsame : iter' = next := by
        unfold stepByte at h
        split_ifs at h <;> cases h <;> rfl
      subst iter'
      obtain ⟨accepted, ha, hr⟩ := ih next phase' dot' exp' hs' (by omega) hb' ht hm'
      exact ⟨accepted, hloop.trans ha, hr.trans hlang⟩

theorem is_number_spec (arg : Slice U8) :
    ∃ out, is_number arg = ok out ∧ (out = true ↔ NumberLanguage arg.val) := by
  unfold is_number core.slice.Slice.iter
    core.iter.traits.iterator.Iterator.enumerate.trait_default
    core.iter.traits.iterator.Iterator.enumerate.default
  simp only [bind_ok]
  exact loop_total arg arg.val ⟨⟨arg, 0⟩, 0#usize⟩ .start false none
    rfl rfl (Nat.zero_le _) List.drop_zero ⟨rfl, rfl, rfl⟩

theorem is_negative_number_spec (arg : Slice U8) :
    ∃ out, is_negative_number arg = ok out ∧
      (out = true ↔ NegativeNumberLanguage arg.val) := by
  unfold is_negative_number
  generalize harg : arg.val = bytes
  cases bytes with
  | nil =>
    exact ⟨false, by simp [UScalar.eq_equiv, harg],
      by simp [NegativeNumberLanguage]⟩
  | cons byte bytes =>
    have hlen : 1 ≤ arg.length := by simp [Slice.length, harg]
    have hnonzero : arg.len ≠ 0#usize := by
      simp [harg]
    have hindexBound : (0#usize : Usize).val < arg.length := by
      change 0 < arg.val.length
      exact hlen
    obtain ⟨first, hget, hbyte⟩ := total (Slice.index_usize_spec arg 0#usize hindexBound)
    have hfirst : first = byte := by simpa [harg] using hbyte
    rw [hfirst] at hget
    simp only [ite_eq_right hnonzero, hget, bind_ok, bne_iff_ne]
    by_cases hhyphen : byte = 45#u8
    · simp only [ite_eq_right (fun hn : byte ≠ 45#u8 => hn hhyphen),
        Slice.index_SliceIndexRangeFromUsizeSliceInst]
      obtain ⟨tail, hslice, htail, _⟩ := total
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
          { start := 1#usize } arg (by simpa using hlen))
      have hbytes : tail.val = bytes := by simpa [harg] using htail
      obtain ⟨out, hout, hlang⟩ := is_number_spec tail
      refine ⟨out, ?_, ?_⟩
      · simpa only [hslice, bind_ok] using hout
      · simpa [NegativeNumberLanguage, hhyphen, hbytes] using hlang
    · exact ⟨false, by simp [hhyphen], by simp [NegativeNumberLanguage, hhyphen]⟩

#print axioms is_number_spec
#print axioms is_negative_number_spec

end ClapLex.NumberProof
