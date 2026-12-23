/-
  Adapted profile: `skip_ignore` and `decode_wrap_block_a` on arbitrary input, relative to
  `die_PadArb` (arbitrary-input property of `decode_pad_mut_a`).
-/
import Proofs.DecodeIgnoreErrHyp
import Proofs.DecodeIgnoreErrMath
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- Characters kept by the model after dropping ignored ones. -/
def die_strip (ig : Nat → Bool) (l : List Nat) : List Nat := l.filter (fun c => !ig c)

theorem die_strip_append (ig : Nat → Bool) (A B : List Nat) :
    die_strip ig (A ++ B) = die_strip ig A ++ die_strip ig B := by
  simp [die_strip, List.filter_append]

theorem die_strip_length_le (ig : Nat → Bool) (l : List Nat) : (die_strip ig l).length ≤ l.length :=
  List.length_filter_le _ _

theorem die_strip_of_none (ig : Nat → Bool) (l : List Nat) (h : ∀ c ∈ l, ig c = false) :
    die_strip ig l = l := by
  unfold die_strip; rw [List.filter_eq_self]; intro c hc; simp [h c hc]

theorem die_strip_of_all (ig : Nat → Bool) (l : List Nat) (h : ∀ c ∈ l, ig c = true) :
    die_strip ig l = [] := by
  unfold die_strip; rw [List.filter_eq_nil_iff]; intro c hc; simp [h c hc]

/-- `ig` on the characters of `l` in `[i, j)`. -/
theorem die_strip_take_skip (ig : Nat → Bool) (l : List Nat) (i j : Nat) (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → ig (l[k]!) = true) :
    die_strip ig (l.take j) = die_strip ig (l.take i) := by
  rw [show j = i + (j - i) by omega, List.take_add, die_strip_append,
    die_strip_of_all ig ((l.drop i).take (j - i)), List.append_nil]
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  simp only [List.length_take, List.length_drop] at hk
  have := h (i + k) (by omega) (by omega)
  rw [List.getElem_take, List.getElem_drop]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
  simpa using this

theorem die_strip_take_succ (ig : Nat → Bool) (l : List Nat) (j : Nat) (hj : j < l.length)
    (h : ig (l[j]!) = false) :
    die_strip ig (l.take (j + 1)) = die_strip ig (l.take j) ++ [l[j]!] := by
  rw [List.take_succ, die_strip_append, List.getElem?_eq_getElem hj]
  have e : l[j]! = l[j] := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [e] at h ⊢
  simp [die_strip, h]

theorem die_strip_prefix (ig : Nat → Bool) (l : List Nat) (i : Nat) :
    die_strip ig l = die_strip ig (l.take i) ++ die_strip ig (l.drop i) := by
  rw [← die_strip_append, List.take_append_drop]

/-- Weak C-DEC-ERR-POS class conditions for an error kind at character `c`. -/
def die_cls (P : Params) (c : Nat) (k : DecodeKind) : Prop :=
  (k = .Symbol → ∀ v, P.classify c ≠ .symbol v) ∧
  (k = .Trailing → (∃ v, P.classify c = .symbol v) ∧ P.ctbEff = true) ∧
  (k = .Padding → P.classify c = .padding)

/-- Model acceptance of a stripped string. -/
def die_D (P : Params) (t : List Nat) : Option (List Nat) :=
  die_okOf (DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff t)

theorem die_D_ok {P : Params} {t x : List Nat}
    (h : DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff t = .ok x) : die_D P t = some x := by
  unfold die_D; rw [h]; rfl

theorem die_D_cases (P : Params) (t : List Nat) :
    (∃ x, DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff t = .ok x ∧ die_D P t = some x) ∨
    (∃ k q, DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff t = .err k q ∧ die_D P t = none) := by
  unfold die_D
  cases DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff t with
  | ok x => exact Or.inl ⟨x, rfl, rfl⟩
  | err k q => exact Or.inr ⟨k, q, rfl, rfl⟩

/-- `skip_ignore` on arbitrary input. -/
theorem die_skip_ignore_spec (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8)
    (q : Std.Usize) (hq : q.val ≤ input.length) :
    skip_ignore vt input q ⦃ r => q.val ≤ r.val ∧ r.val ≤ input.length ∧
      (∀ j, q.val ≤ j → j < r.val → wiIgn vt ((vals input)[j]!)) ∧
      (r.val < input.length → ¬ wiIgn vt ((vals input)[r.val]!)) ⦄ := by
  unfold skip_ignore skip_ignore_loop
  apply loop.spec_decr_nat (measure := fun (i : Std.Usize) => input.length - i.val)
    (inv := fun i => q.val ≤ i.val ∧ i.val ≤ input.length ∧
      ∀ j, q.val ≤ j → j < i.val → wiIgn vt ((vals input)[j]!))
  · intro i ⟨h1, h2, h3⟩
    unfold skip_ignore_loop.body
    by_cases hlt : i < Slice.len input
    · rw [if_pos hlt]
      have hil : i.val < input.val.length := by
        have := (UScalar.lt_equiv i (Slice.len input)).mp hlt
        simpa [Slice.len, Slice.length] using this
      step as ⟨y, hy⟩
      have hyb : y.val < 256 := by have := y.hBounds; simpa using this
      simp only [lift, bind_ok]
      have hcast : (UScalar.cast UScalarTy.Usize y).val = y.val := by
        simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by omega : y.val < 2 ^ 32))]
      have hidx : (UScalar.cast UScalarTy.Usize y).val < vt.length := by
        rw [hcast]; simp [Std.Array.length]; omega
      step as ⟨v, hv⟩
      have hvv : v.val = (vt.val[(vals input)[i.val]!]!).val := by
        have hvl : y.val < vt.val.length := by
          have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
        rw [hv]; simp only [hcast]
        rw [← wi_vals_getElem input i.val hil, ← hy]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
      have hil' : i.val < input.length := by simpa [Slice.length] using hil
      by_cases hig : v = IGNORE
      · rw [if_pos hig]
        have hv129 : v.val = 129 := by rw [hig, wi_IGNORE_val]
        have hmax : i.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro j hj1 hj2
        by_cases hji : j = i.val
        · subst hji; unfold wiIgn; rw [← hvv, hv129]
        · exact h3 j hj1 (by omega)
      · rw [if_neg hig]
        simp only [WP.spec_ok]
        refine ⟨h1, h2, h3, fun _ => ?_⟩
        intro hw; apply hig
        apply UScalar.eq_of_val_eq
        rw [wi_IGNORE_val, hvv]; exact hw
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : ¬ i.val < input.length := by
        intro h; apply hlt; apply (UScalar.lt_equiv i (Slice.len input)).mpr
        simpa [Slice.len, Slice.length] using h
      exact ⟨h1, h2, h3, fun h => absurd h this⟩
  · exact ⟨le_rfl, hq, fun j h1 h2 => by omega⟩

/-- `decode_pad_len_a` with padding on a length that is not a multiple of the block. -/
theorem die_decode_pad_len_err (bit len : Std.Usize) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hl : len.val ≤ Usize.max / 8) (hm : len.val % decLen bit.val ≠ 0) :
    adapted.decode_pad_len_a bit true len ⦃ r => ∃ e : DecodeError,
      r = core.result.Result.Err e ∧ e.position.val = len.val / decLen bit.val * decLen bit.val ∧
      e.kind = DecodeKind.Length ⦄ := by
  unfold adapted.decode_pad_len_a
  apply WP.spec_bind (decode_wrap_len_a_spec bit true len hb1 hb2 hl)
  rintro ⟨i, i1⟩ hpr
  simp only [ite_true] at hpr
  obtain ⟨h1, h2⟩ := hpr
  have : ¬ i = len := by
    intro h; rw [h] at h1
    have := Nat.mod_add_div len.val (decLen bit.val)
    rw [Nat.mul_comm] at h1; omega
  show WP.spec (if i = len then _ else ok (core.result.Result.Err
    { position := i, kind := DecodeKind.Length })) _
  rw [if_neg this, WP.spec_ok]
  exact ⟨_, rfl, h1, rfl⟩

theorem die_take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.set_eq_take_append_cons_drop, if_pos hi, List.take_append,
    List.take_of_length_le (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), Nat.add_sub_cancel_left]
  rfl

theorem die_ig_of_wi (vt : Std.Array Std.U8 256#usize) (ig : Nat → Bool)
    (hig : ∀ c < 256, (wiIgn vt c ↔ ig c = true)) (T : Slice Std.U8) (k : Nat) (hk : k < T.length) :
    (wiIgn vt ((vals T)[k]!) ↔ ig ((vals T)[k]!) = true) := by
  apply hig
  have : k < (vals T).length := by rw [vals_length]; exact hk
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem this]
  exact vals_lt T _ (List.getElem_mem this)

/-- The symbol-collecting loop of `decode_wrap_block_a` on arbitrary input. -/
theorem die_wrap_block_loop (vt : Std.Array Std.U8 256#usize) (T : Slice Std.U8)
    (d : Std.Usize) (dl : Nat) (hd : d.val = dl) (hdl8 : dl ≤ 8)
    (ig : Nat → Bool) (hig : ∀ c < 256, (wiIgn vt c ↔ ig c = true)) :
    ∀ (a : Std.Array Std.U8 8#usize) (a1 : Std.Array Std.Usize 8#usize) (i1 i2 : Std.Usize),
    i1.val ≤ dl → i2.val ≤ T.length →
    die_strip ig ((vals T).take i2.val) = (a.val.take i1.val).map (·.val) →
    (∀ j < i1.val, (a1.val[j]!).val < i2.val ∧ (vals T)[(a1.val[j]!).val]! = (a.val[j]!).val) →
    adapted.decode_wrap_block_a_loop vt T d a a1 i1 i2 ⦃ res =>
      res.2.2.1.val ≤ dl ∧ res.2.2.2.val ≤ T.length ∧
      die_strip ig ((vals T).take res.2.2.2.val) = (res.1.val.take res.2.2.1.val).map (·.val) ∧
      (∀ j < res.2.2.1.val, (res.2.1.val[j]!).val < res.2.2.2.val ∧
        (vals T)[(res.2.1.val[j]!).val]! = (res.1.val[j]!).val) ∧
      (res.2.2.1.val < dl → res.2.2.2.val = T.length) ⦄ := by
  intro a a1 i1 i2 hi1 hi2 hs hsh
  unfold adapted.decode_wrap_block_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array Std.U8 8#usize × Std.Array Std.Usize 8#usize × Std.Usize × Std.Usize) =>
      dl - q.2.2.1.val)
    (inv := fun q => q.2.2.1.val ≤ dl ∧ q.2.2.2.val ≤ T.length ∧
      die_strip ig ((vals T).take q.2.2.2.val) = (q.1.val.take q.2.2.1.val).map (·.val) ∧
      (∀ j < q.2.2.1.val, (q.2.1.val[j]!).val < q.2.2.2.val ∧
        (vals T)[(q.2.1.val[j]!).val]! = (q.1.val[j]!).val))
  · rintro ⟨a', a1', i1', i2'⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    unfold adapted.decode_wrap_block_a_loop.body
    dsimp only
    by_cases hlt : i1' < d
    · rw [if_pos hlt]
      have hlt' : i1'.val < dl := by
        have := (UScalar.lt_equiv i1' d).mp hlt; rw [← hd]; simpa using this
      apply WP.spec_bind (die_skip_ignore_spec vt T i2' h2)
      rintro i3 ⟨hq1, hq2, hq3, hq4⟩
      have hTlen : (Slice.len T).val = T.length := by simp [Slice.len, Slice.length]
      have hskip : die_strip ig ((vals T).take i3.val) = die_strip ig ((vals T).take i2'.val) :=
        die_strip_take_skip ig (vals T) _ _ hq1 (fun k hk1 hk2 =>
          (die_ig_of_wi vt ig hig T k (by omega)).mp (hq3 k hk1 hk2))
      by_cases hend : i3 = Slice.len T
      · rw [if_pos hend]
        simp only [WP.spec_ok]
        have hi3 : i3.val = T.length := by rw [hend, hTlen]
        refine ⟨h1, by omega, by rw [hskip]; exact h3, fun j hj => ⟨by have := (h4 j hj).1; omega,
          (h4 j hj).2⟩, fun _ => hi3⟩
      · rw [if_neg hend]
        have hi3lt : i3.val < T.length := by
          have : i3.val ≠ T.length := fun h => hend (UScalar.eq_of_val_eq (by rw [h, hTlen]))
          omega
        have hi18 : i1'.val < 8 := by omega
        step as ⟨a2, ha2⟩
        have hi3l : i3.val < T.val.length := by simpa [Slice.length] using hi3lt
        step as ⟨i5, hi5⟩
        step as ⟨a3, ha3⟩
        have hm1 : i1'.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨i6, hi6⟩
        have hm2 : i3.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨i7, hi7⟩
        have hi5v : i5.val = (vals T)[i3.val]! := by rw [hi5]; exact wi_vals_getElem T i3.val hi3l
        have hnig : ig ((vals T)[i3.val]!) = false := by
          have := (die_ig_of_wi vt ig hig T i3.val hi3lt).not.mp (hq4 hi3lt)
          simpa using this
        have ha'l : i1'.val < a'.val.length := by simp; omega
        have ha1'l : i1'.val < a1'.val.length := by simp; omega
        refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
        · rw [hi7, die_strip_take_succ ig (vals T) i3.val (by rw [vals_length]; exact hi3lt) hnig,
            hskip, h3, hi6, ha3]
          simp only [Std.Array.set_val_eq]
          rw [die_take_set_succ _ _ _ ha'l, List.map_append, hi5v]
          rfl
        · intro j hj
          rw [hi6] at hj
          rw [ha2, ha3]
          simp only [Std.Array.set_val_eq]
          by_cases hji : j = i1'.val
          · subst hji
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self ha1'l,
              List.getElem!_eq_getElem?_getD, List.getElem?_set_self ha'l]
            simp only [Option.getD_some]
            exact ⟨by omega, hi5v.symm⟩
          · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
              ← List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD (l := a'.val.set _ _),
              List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
            have := h4 j (by omega)
            exact ⟨by omega, this.2⟩
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have heq : i1'.val = dl := by
        have : ¬ i1'.val < d.val := fun h => hlt ((UScalar.lt_equiv i1' d).mpr (by simpa using h))
        omega
      exact ⟨h1, h2, h3, h4, fun h => absurd heq (by omega)⟩
  · exact ⟨hi1, hi2, hs, hsh⟩

theorem die_wb_closure_spec (a3 : Std.Array Std.Usize 8#usize) (e : DecodeError)
    (h : e.position.val < 8) :
    adapted.decode_wrap_block_a.closure.Insts.CoreOpsFunctionFnOnceTupleDecodeErrorDecodeError.call_once
      a3 e ⦃ r => r.position = a3.val[e.position.val]! ∧ r.kind = e.kind ⦄ := by
  unfold adapted.decode_wrap_block_a.closure.Insts.CoreOpsFunctionFnOnceTupleDecodeErrorDecodeError.call_once
  have : e.position.val < a3.length := by simp; omega
  step as ⟨i, hi⟩
  refine ⟨?_, rfl⟩
  rw [hi]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using this)]

theorem die_wb_closure1_spec (a3 : Std.Array Std.Usize 8#usize) (part : DecodePartial)
    (h : part.error.position.val < 8) (hr : part.read.val = 0) (hw : part.written.val = 0) :
    adapted.decode_wrap_block_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodeError.call_once
      a3 part ⦃ r => r.position = a3.val[part.error.position.val]! ∧ r.kind = part.error.kind ⦄ := by
  unfold adapted.decode_wrap_block_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodeError.call_once
  have hr' : part.read = 0#usize := UScalar.eq_of_val_eq (by rw [hr]; rfl)
  have hw' : part.written = 0#usize := UScalar.eq_of_val_eq (by rw [hw]; rfl)
  simp only [hr', hw', massert, ite_true, bind_ok, decide_true]
  have : part.error.position.val < a3.length := by simp; omega
  step as ⟨i, hi⟩
  refine ⟨?_, rfl⟩
  rw [hi]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using this)]

/-- Outcome of `decode_wrap_block_a` on arbitrary input `T` (output window `O`). -/
def die_WB (P : Params) (ig : Nat → Bool) (T O : Slice Std.U8)
    (res : core.result.Result (Std.Usize × Std.Usize) DecodeError × Slice Std.U8) : Prop :=
  res.2.length = O.length ∧
  (die_strip ig (vals T) = [] →
    ∃ i n : Std.Usize, res.1 = core.result.Result.Ok (i, n) ∧ i.val = T.length ∧ n.val = 0) ∧
  (0 < (die_strip ig (vals T)).length → (die_strip ig (vals T)).length < decLen P.bit →
    ∃ e : DecodeError, res.1 = core.result.Result.Err e ∧ e.kind = .Length ∧
      e.position.val < T.length) ∧
  (decLen P.bit ≤ (die_strip ig (vals T)).length →
    (∀ z, die_D P ((die_strip ig (vals T)).take (decLen P.bit)) = some z →
      ∃ i n : Std.Usize, res.1 = core.result.Result.Ok (i, n) ∧ 0 < i.val ∧ i.val ≤ T.length ∧
        die_strip ig ((vals T).take i.val) = (die_strip ig (vals T)).take (decLen P.bit) ∧
        n.val = z.length ∧ (vals res.2).take z.length = z) ∧
    (die_D P ((die_strip ig (vals T)).take (decLen P.bit)) = none →
      ∃ e : DecodeError, res.1 = core.result.Result.Err e ∧ e.position.val < T.length ∧
        e.kind ≠ .Length ∧ die_cls P ((vals T).getD e.position.val 0) e.kind))

theorem die_vals_back_to (O s2 : Slice Std.U8) (back : Slice Std.U8 → Slice Std.U8)
    (h : ∀ s', (back s').val = O.val.setSlice! 0 s'.val) :
    vals (back s2) = (vals O).setSlice! 0 (vals s2) ∧ (back s2).length = O.length := by
  refine ⟨?_, ?_⟩
  · unfold vals; rw [h]; simp [List.map_setSlice!]
  · simp only [Slice.length]; rw [h]; simp

theorem die_D_nil (P : Params) (p : Nat) (hp : P.pad = some p) : die_D P [] = some [] := by
  unfold die_D; rw [hp]; exact die_decode_nil _ _ _ _ _

theorem die_decode_nil_eq (P : Params) (p : Nat) (hp : P.pad = some p) :
    DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff [] = .ok [] := by
  rw [hp]; simp [DataEncodingSpec.decode, seqBlocks]

/-- Facts of a model-accepted stripped string `t` of `m` blocks. -/
theorem die_D_facts (P : Params) (p : Nat) (hp : P.pad = some p) (hb1 : 1 ≤ P.bit)
    (hb2 : P.bit ≤ 6) (m : Nat) (t z : List Nat) (ht : t.length = decLen P.bit * m)
    (h : die_D P t = some z) : (∀ c ∈ t, c ∈ P.symbols ∨ c = p) ∧ z.length ≤ m * encLen P.bit := by
  unfold die_D at h; rw [hp] at h
  exact die_decode_facts P.bit hb1 hb2 P.msb P.symbols P.ctbEff p m t z ht h

theorem die_wrap_block_spec (P : Params) (p : Nat) (hp : P.pad = some p) (hArb : die_PadArb P)
    (bit : Std.Usize) (hb : bit.val = P.bit) (hb1 : 1 ≤ P.bit) (hb2 : P.bit ≤ 6)
    (vt : Std.Array Std.U8 256#usize)
    (htab : ∀ c < 256, (vt.val[c]!).val = classByte (P.classify c))
    (ig : Nat → Bool) (hig : ∀ c < 256, (wiIgn vt c ↔ ig c = true)) (T O : Slice Std.U8)
    (hO : decLen P.bit ≤ (die_strip ig (vals T)).length → encLen P.bit ≤ O.length) :
    adapted.decode_wrap_block_a bit P.msb P.ctbEff vt true T O ⦃ res => die_WB P ig T O res ⦄ := by
  have hsz := block_sizes P.bit hb1 hb2
  have hdl1 := ew_decLen_pos P.bit hb1 hb2
  have hdl8 : decLen P.bit ≤ 8 := by
    have : P.bit = 1 ∨ P.bit = 2 ∨ P.bit = 3 ∨ P.bit = 4 ∨ P.bit = 5 ∨ P.bit = 6 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h]
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold adapted.decode_wrap_block_a
  step as ⟨d, hd⟩
  rw [hb] at hd
  apply WP.spec_bind (die_wrap_block_loop vt T d (decLen P.bit) hd hdl8 ig hig
    (Std.Array.repeat 8#usize 0#u8) (Std.Array.repeat 8#usize 0#usize) 0#usize 0#usize
    (by simp) (by simp) (by simp [die_strip]) (by simp))
  rintro ⟨a2, a3, i1, i2⟩ ⟨h1, h2, h3, h4, h5⟩
  simp only at h1 h2 h3 h4 h5
  -- the collected characters
  have hpre := die_strip_prefix ig (vals T) i2.val
  rw [h3] at hpre
  have hBl : ((a2.val.take i1.val).map (·.val)).length = i1.val := by simp; omega
  have hbuf : ∀ j < i1.val, (vals T).getD (a3.val[j]!).val 0 = (a2.val[j]!).val := by
    intro j hj
    have := (h4 j hj).2
    rw [List.getD_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]; exact this
  have hbufv : ∀ j < i1.val, ((a2.val.take i1.val).map (·.val)).getD j 0 = (a2.val[j]!).val := by
    intro j hj
    have hj8 : j < a2.val.length := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take, hj,
      List.getElem?_eq_getElem hj8]
  by_cases hfull : i1.val = decLen P.bit
  · ---- a full block was collected
    have hTd : (die_strip ig (vals T)).take (decLen P.bit) = (a2.val.take i1.val).map (·.val) := by
      rw [hpre, List.take_left' (by rw [hBl, hfull])]
    have hTl : decLen P.bit ≤ (die_strip ig (vals T)).length := by
      rw [hpre, List.length_append, hBl, hfull]; omega
    have hi1l : i1.val ≤ Usize.max / 8 := by omega
    apply WP.spec_bind (decode_pad_len_true_spec bit i1 (by omega) (by omega) hi1l
      (by rw [hfull, hb]; exact Nat.mod_self _))
    rintro r ⟨o, rfl, hov⟩
    have hov' : o.val = encLen P.bit := by
      rw [hov, hfull, hb, Nat.div_self (by omega), Nat.one_mul]
    erw [map_err_ok_eq]
    rw [bind_ok, branch_ok_eq, bind_ok]
    simp only
    have hi1s : i1.val ≤ (Std.Array.to_slice a2).length := by simp; omega
    step as ⟨s, hsv, hsl⟩
    have hoO : o.val ≤ O.length := by rw [hov']; exact hO hTl
    step as ⟨s1, back, hs1v, hs1l, hback⟩
    have hvs : vals s = (a2.val.take i1.val).map (·.val) := by
      unfold vals; rw [hsv]; simp [List.slice]
    have hslen : s.length = decLen P.bit := by rw [hsl, hfull]
    obtain ⟨hvb, hbl⟩ := die_vals_back_to O s1 back hback
    step with (hArb bit vt hb htab s s1 (by rw [hslen]; exact Nat.mod_self _)
      (by rw [hs1l, hslen, hov', Nat.div_self (by omega), Nat.one_mul]) (by rw [hslen]; omega))
      as ⟨r2, s2, hok, herr⟩
    rcases die_D_cases P (vals s) with ⟨x, hx, hDx⟩ | ⟨k, q, hkq, hDn⟩
    · obtain ⟨n, hr2, hn, hpx⟩ := hok x hx
      rw [hr2]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      split
      case h_2 => rename_i hb'; cases hb'
      rename_i hc; cases hc
      rw [WP.spec_ok]
      refine ⟨hbl, fun h => ?_, fun h0 h1' => ?_, fun _ => ⟨fun z hz => ?_, fun hn' => ?_⟩⟩
      · rw [h] at hTl; simp at hTl; omega
      · omega
      · rw [hTd, ← hvs, hDx] at hz; cases hz
        have hxl : x.length ≤ (vals s2).length := by
          have := congrArg List.length hpx; rw [List.length_take] at this; omega
        have hxle : x.length ≤ encLen P.bit := by
          have := (die_D_facts P p hp hb1 hb2 1 (vals s) x (by rw [vals_length, hslen]; ring)
            hDx).2
          omega
        refine ⟨i2, _, rfl, ?_, h2, by rw [h3, hTd], hn, ?_⟩
        · have := (h4 0 (by omega)).1; omega
        · rw [hvb, ← Nat.zero_add x.length, take_setSlice_le _ _ _ _ (by
            rw [vals_length, Nat.zero_add]; have := hO hTl; omega) hxl]
          simp [hpx]
      · rw [hTd, ← hvs, hDx] at hn'; cases hn'
    · obtain ⟨part, hr2, hrd, hrp, hpl, hplen, ⟨y, hy, hwy, hpy⟩, _, hknl, hcl1, hcl2, hcl3⟩ :=
        herr k q hkq
      rw [hslen] at hplen
      have hread0 : part.read.val = 0 := by
        rcases Nat.eq_zero_or_pos part.read.val with h0 | h0
        · exact h0
        · have := Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero hrd); omega
      rw [hread0, List.take_zero, die_decode_nil_eq P p hp] at hy
      cases hy
      rw [hr2]
      erw [de_map_err_err_eq]
      have hpos8 : part.error.position.val < 8 := by omega
      step with (die_wb_closure1_spec a3 part hpos8 hread0 (by rw [hwy]; rfl)) as ⟨e', he1, he2⟩
      rw [de_branch_err_eq, bind_ok]
      split
      · rename_i h; cases h
      rename_i r4 h
      cases h
      rw [de_from_residual_err_eq, bind_ok, WP.spec_ok]
      refine ⟨hbl, fun h => ?_, fun h0 h1' => ?_, fun _ => ⟨fun z hz => ?_, fun _ => ?_⟩⟩
      · rw [h] at hTl; simp at hTl; omega
      · omega
      · rw [hTd, ← hvs, hDn] at hz; cases hz
      · have hpi : part.error.position.val < i1.val := by omega
        refine ⟨e', rfl, ?_, ?_, ?_⟩
        · rw [he1]; have := (h4 part.error.position.val hpi).1; omega
        · rw [he2]; exact hknl
        · rw [he1, he2, hbuf _ hpi, ← hbufv _ hpi, ← hvs]
          exact ⟨hcl1, hcl2, hcl3⟩
  · ---- the input ran out before a full block
    have hi1lt : i1.val < decLen P.bit := by omega
    have hi2T := h5 hi1lt
    have hstrip : die_strip ig (vals T) = (a2.val.take i1.val).map (·.val) := by
      rw [hpre, hi2T, List.drop_eq_nil_of_le (by rw [vals_length])]
      simp [die_strip]
    have hUl : (die_strip ig (vals T)).length = i1.val := by rw [hstrip, hBl]
    by_cases hz : i1.val = 0
    · -- nothing left: decoding the empty buffer
      apply WP.spec_bind (decode_pad_len_true_spec bit i1 (by omega) (by omega) (by rw [hz]; omega)
        (by rw [hz]; simp))
      rintro r ⟨o, rfl, hov⟩
      have hov0 : o.val = 0 := by rw [hov, hz]; simp
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      simp only
      have hi1s : i1.val ≤ (Std.Array.to_slice a2).length := by simp; omega
      step as ⟨s, hsv, hsl⟩
      have hoO : o.val ≤ O.length := by omega
      step as ⟨s1, back, hs1v, hs1l, hback⟩
      have hslen : s.length = 0 := by rw [hsl, hz]
      have hvs : vals s = [] := List.eq_nil_of_length_eq_zero (by rw [vals_length, hslen])
      obtain ⟨_, hbl⟩ := die_vals_back_to O s1 back hback
      step with (hArb bit vt hb htab s s1 (by rw [hslen]; simp)
        (by rw [hs1l, hslen, hov0]; simp) (by rw [hslen]; omega))
        as ⟨r2, s2, hok, herr⟩
      obtain ⟨n, hr2, hn, _⟩ := hok [] (by rw [hvs]; exact die_decode_nil_eq P p hp)
      rw [hr2]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      split
      case h_2 => rename_i hb'; cases hb'
      rename_i hc; cases hc
      rw [WP.spec_ok]
      refine ⟨hbl, fun _ => ⟨i2, _, rfl, hi2T, by rw [hn]; rfl⟩, fun h0 _ => ?_, fun h => ?_⟩
      · omega
      · omega
    · -- a partial block: length error at the first collected character
      apply WP.spec_bind (die_decode_pad_len_err bit i1 (by omega) (by omega) (by omega)
        (by rw [hb, Nat.mod_eq_of_lt hi1lt]; exact hz))
      rintro r ⟨e, rfl, hep, hek⟩
      have hep0 : e.position.val = 0 := by rw [hep, hb, Nat.div_eq_of_lt hi1lt]; simp
      erw [de_map_err_err_eq]
      step with (die_wb_closure_spec a3 e (by omega)) as ⟨e', he1, he2⟩
      rw [de_branch_err_eq, bind_ok]
      split
      · rename_i h; cases h
      rename_i r4 h
      cases h
      rw [de_from_residual_err_eq, bind_ok, WP.spec_ok]
      refine ⟨rfl, fun h => ?_, fun _ _ => ⟨e', rfl, by rw [he2, hek], ?_⟩, fun h => ?_⟩
      · rw [h] at hUl; simp at hUl; omega
      · rw [he1, hep0]; have := (h4 0 (by omega)).1; omega
      · omega

end DataEncodingProofs
