import Specs
/-! # `PartialEq for Parser` (adapted copy): soundness

Proof role output (installed 2026-12-15 after primary review): `eq_adapted` always returns,
and `true` implies equal abstract states (`Parser_eq_sound`). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec

namespace AnstyleParseAdaptedProofs.ParserEq

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

theorem oscLoop (a b : Array (Usize × Usize) 16#usize) :
    ∃ r, osc_params_eq_adapted a b = ok r ∧ (r = true → a = b) := by
  apply ok_of_spec
  unfold osc_params_eq_adapted osc_params_eq_adapted_loop
  apply loop.spec_decr_nat (fun i : Usize => 16 - i.val)
    (fun i : Usize => i.val ≤ 16 ∧ ∀ j < i.val, a.val[j]? = b.val[j]?)
  · intro i ⟨hi, heq⟩
    unfold osc_params_eq_adapted_loop.body
    have hM : MAX_OSC_PARAMS = 16#usize := by unfold MAX_OSC_PARAMS; rfl
    rw [hM]
    by_cases hlt : i.val < 16
    · have hlt' : i < 16#usize := by scalar_tac
      simp only [hlt', ite_true]
      obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ xa, a.val[i.val]? = some xa :=
        ⟨_, List.getElem?_eq_getElem (show i.val < a.val.length by simp; omega)⟩
      obtain ⟨⟨y1, y2⟩, hy⟩ : ∃ xb, b.val[i.val]? = some xb :=
        ⟨_, List.getElem?_eq_getElem (show i.val < b.val.length by simp; omega)⟩
      have ha : Array.index_usize a i = ok (x1, x2) := by
        simp only [Array.index_usize, Array.getElem?_Usize_eq, hx]
      have hb : Array.index_usize b i = ok (y1, y2) := by
        simp only [Array.index_usize, Array.getElem?_Usize_eq, hy]
      rw [ha, hb]
      simp only [bind_ok]
      by_cases h1 : x1.val = y1.val
      · by_cases h2 : x2.val = y2.val
        · have e1 : x1 = y1 := by scalar_tac
          have e2 : x2 = y2 := by scalar_tac
          subst e1 e2
          obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          simp [hi5, spec_ok]
          have hv : i5.val = i.val + 1 := by simp at hi5v; omega
          refine ⟨by omega, fun j hj => ?_, by omega⟩
          by_cases hji : j < i.val
          · exact heq j hji
          · have : j = i.val := by omega
            subst this
            rw [hx, hy]
        · simp [h1, h2, spec_ok]
      · simp [h1, spec_ok]
    · have hge : ¬ i < 16#usize := by scalar_tac
      simp only [hge, ite_false, spec_ok]
      intro _
      rw [Array.eq_iff]
      apply List.ext_getElem?
      intro j
      by_cases hj : j < 16
      · exact heq j (by omega)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · exact ⟨by simp, by simp⟩

theorem groupStart_zero (gs : List (List Nat)) : groupStart gs 0 = 0 := by
  simp [groupStart]

theorem groupStart_cons_succ (g : List Nat) (gs : List (List Nat)) (i : Nat) :
    groupStart (g :: gs) (i + 1) = g.length + groupStart gs i := by
  simp [groupStart]

theorem totalValues_cons (g : List Nat) (gs : List (List Nat)) :
    totalValues (g :: gs) = g.length + totalValues gs := by
  simp [totalValues]

theorem length_flatten_eq (gs : List (List Nat)) : gs.flatten.length = totalValues gs := by
  simp [totalValues, List.length_flatten]

/-- Group `k` sits at offset `groupStart gs k` in the flattened list. -/
theorem flatten_slice_group : ∀ (gs : List (List Nat)) (k : Nat) (g : List Nat),
    gs[k]? = some g →
    groupStart gs k + g.length ≤ totalValues gs ∧
    groupStart gs (k + 1) = groupStart gs k + g.length ∧
    ((gs.flatten.drop (groupStart gs k)).take g.length) = g
  | [], k, g, h => by simp at h
  | g0 :: gs, 0, g, h => by
    simp at h; subst h
    simp [groupStart, totalValues]
  | g0 :: gs, k + 1, g, h => by
    simp at h
    obtain ⟨h1, h2, h3⟩ := flatten_slice_group gs k g h
    refine ⟨?_, ?_, ?_⟩
    · rw [groupStart_cons_succ, totalValues_cons]; omega
    · rw [groupStart_cons_succ, groupStart_cons_succ]; omega
    · rw [groupStart_cons_succ, List.flatten_cons, List.drop_append, List.drop_eq_nil_of_le (by omega)]
      simpa using h3

theorem groupStart_length : ∀ (gs : List (List Nat)), groupStart gs gs.length = totalValues gs
  | [] => rfl
  | g :: gs => by rw [List.length_cons, groupStart_cons_succ, groupStart_length gs, totalValues_cons]

theorem groupStart_lt_of_lt : ∀ (gs : List (List Nat)) (k : Nat), (∀ g ∈ gs, g ≠ []) →
    k < gs.length → groupStart gs k < totalValues gs
  | [], k, _, h => by simp at h
  | g :: gs, 0, hne, _ => by
    have : g ≠ [] := hne g (by simp)
    have : 0 < g.length := List.length_pos_iff.mpr this
    rw [groupStart_zero, totalValues_cons]; omega
  | g :: gs, k + 1, hne, h => by
    have := groupStart_lt_of_lt gs k (fun g' hg' => hne g' (by simp [hg'])) (by simpa using h)
    rw [groupStart_cons_succ, totalValues_cons]; omega

theorem groupStart_le : ∀ (gs : List (List Nat)) (k : Nat), groupStart gs k ≤ totalValues gs
  | [], k => by simp [groupStart, totalValues]
  | g :: gs, 0 => by rw [groupStart_zero]; omega
  | g :: gs, k + 1 => by
    have := groupStart_le gs k
    rw [groupStart_cons_succ, totalValues_cons]; omega

theorem totalValues_eq_zero (gs : List (List Nat)) (hne : ∀ g ∈ gs, g ≠ []) :
    totalValues gs = 0 ↔ gs = [] := by
  constructor
  · intro h
    cases gs with
    | nil => rfl
    | cons g gs =>
      have := groupStart_lt_of_lt (g :: gs) 0 hne (by simp)
      omega
  · intro h; subst h; rfl

/-- Uniqueness of the abstraction given the same flattened values and group-length slots. -/
theorem groups_unique : ∀ (gs gs' : List (List Nat)) (f : Nat → Option Nat),
    (∀ g ∈ gs, g ≠ []) → (∀ g ∈ gs', g ≠ []) →
    gs.flatten = gs'.flatten →
    (∀ i g, gs[i]? = some g → f (groupStart gs i) = some g.length) →
    (∀ i g, gs'[i]? = some g → f (groupStart gs' i) = some g.length) →
    gs = gs'
  | [], [], _, _, _, _, _, _ => rfl
  | [], g' :: gs', _, _, hne', hfl, _, _ => by
    have : g' ≠ [] := hne' g' (by simp)
    simp at hfl; exact absurd hfl.1 this
  | g :: gs, [], _, hne, _, hfl, _, _ => by
    have : g ≠ [] := hne g (by simp)
    simp at hfl; exact absurd hfl.1 this
  | g :: gs, g' :: gs', f, hne, hne', hfl, hf, hf' => by
    have e1 := hf 0 g rfl
    have e2 := hf' 0 g' rfl
    rw [groupStart_zero] at e1 e2
    have hlen : g.length = g'.length := by
      rw [e1] at e2; exact Option.some.inj e2
    simp only [List.flatten_cons] at hfl
    have hgg : g = g' := by
      have := congrArg (List.take g.length) hfl
      simp [hlen] at this; exact this
    subst hgg
    have hrest : gs.flatten = gs'.flatten := List.append_cancel_left hfl
    have := groups_unique gs gs' (fun n => f (g.length + n))
      (fun x hx => hne x (by simp [hx])) (fun x hx => hne' x (by simp [hx])) hrest
      (fun i x hx => by have := hf (i + 1) x (by simpa using hx); rwa [groupStart_cons_succ] at this)
      (fun i x hx => by have := hf' (i + 1) x (by simpa using hx); rwa [groupStart_cons_succ] at this)
    rw [this]

theorem arrayEq_spec {T : Type} {N : Usize} (inst : core.cmp.PartialEq T T) (a b : Array T N)
    (hNe : ∀ x y, inst.ne x y ⦃ r => r ↔ ¬ (x = y) ⦄) :
    ∃ r, core.array.equality.PartialEqArray.eq inst a b = ok r ∧ (r ↔ a = b) := by
  have heq : core.array.equality.PartialEqArray.eq inst a b
      = core.slice.cmp.PartialEqSlice.eq inst a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (core.slice.cmp.PartialEqSlice.eq_homo_spec inst a.to_slice b.to_slice hNe)
  refine ⟨r, heq ▸ hr, ?_⟩
  rw [hrv, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice, Array.eq_iff]

theorem u8Ne (x y : U8) : core.cmp.PartialEqU8.ne x y ⦃ r => r ↔ ¬ (x = y) ⦄ := by
  simp [spec_ok]
theorem u16Ne (x y : U16) : core.cmp.PartialEqU16.ne x y ⦃ r => r ↔ ¬ (x = y) ⦄ := by
  simp [spec_ok]

theorem paramsEq_storage (p q : params.Params) :
    ∃ r, params.Params.Insts.CoreCmpPartialEqParams.eq p q = ok r ∧
      (r = true ↔ p.current_subparams = q.current_subparams ∧ p.subparams = q.subparams ∧
        p.params = q.params ∧ p.len = q.len) := by
  obtain ⟨r1, h1, h1v⟩ := arrayEq_spec core.cmp.PartialEqU8 p.subparams q.subparams u8Ne
  obtain ⟨r2, h2, h2v⟩ := arrayEq_spec core.cmp.PartialEqU16 p.params q.params u16Ne
  unfold params.Params.Insts.CoreCmpPartialEqParams.eq
  by_cases hc : p.current_subparams = q.current_subparams
  · simp only [hc, ite_true, h1, bind_ok]
    cases r1
    · simp at h1v; simp [h1v]
    · simp at h1v
      simp only [ite_true, h2, bind_ok]
      cases r2
      · simp at h2v; simp [h2v]
      · simp at h2v; simp [h1v, h2v]
  · simp [hc]

theorem allM_zip_eq : ∀ (l1 l2 : List U8), l1.length = l2.length →
    ∃ r, List.allM (fun (xy : U8 × U8) => core.cmp.PartialEqU8.eq xy.1 xy.2) (List.zip l1 l2) = ok r ∧
      (r = true → l1 = l2)
  | [], l2, h => by
    have : l2 = [] := by cases l2 <;> simp_all
    subst this; exact ⟨true, rfl, fun _ => rfl⟩
  | x :: xs, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    obtain ⟨r, hr, hrv⟩ := allM_zip_eq xs ys h
    by_cases hxy : x = y
    · subst hxy
      refine ⟨r, ?_, fun ht => by rw [hrv ht]⟩
      simp [List.zip_cons_cons, hr]
    · refine ⟨false, ?_, fun h => absurd h (by simp)⟩
      simp [List.zip_cons_cons, hxy]; rfl

theorem vecEq_spec (v w : alloc.vec.Vec U8) :
    ∃ r, alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v w = ok r ∧
      (r = true → v.val = w.val) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hl : v.length = w.length
  · simp only [hl, ite_true]
    obtain ⟨r, hr, hrv⟩ := allM_zip_eq v.val w.val hl
    exact ⟨r, hr, hrv⟩
  · simp only [hl, ite_false]
    exact ⟨false, rfl, fun h => absurd h (by simp)⟩

theorem stateEq_dec (s t : state.definitions.State) :
    state.definitions.State.Insts.CoreCmpPartialEqState.eq s t = ok (decide (s = t)) := by
  cases s <;> cases t <;> rfl


/-- OSC fields and current field are determined by the flattened bytes and the field lengths. -/
theorem osc_unique : ∀ (fs fs' : List (List Nat)) (cur cur' : List Nat),
    fs.length = fs'.length →
    (∀ (i : Nat) (f f' : List Nat), fs[i]? = some f → fs'[i]? = some f' → f.length = f'.length) →
    fs.flatten ++ cur = fs'.flatten ++ cur' → fs = fs' ∧ cur = cur'
  | [], [], cur, cur', _, _, h => by simpa using h
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | f :: fs, f' :: fs', cur, cur', hl, hlen, h => by
    have h0 := hlen 0 f f' rfl rfl
    simp only [List.flatten_cons, List.append_assoc] at h
    obtain ⟨hf, hrest⟩ := List.append_inj h h0
    have := osc_unique fs fs' cur cur' (by simpa using hl)
      (fun i g g' hg hg' => hlen (i + 1) g g' (by simpa using hg) (by simpa using hg')) hrest
    exact ⟨by rw [hf, this.1], this.2⟩

theorem abs_eq_of_fields {C : Type} (p q : Parser C) (mp mq : Model C)
    (hp : Abs p mp) (hq : Abs q mq)
    (e_state : p.state = q.state) (e_int : p.intermediates = q.intermediates)
    (e_idx : p.intermediate_idx = q.intermediate_idx)
    (e_cur : p.params.current_subparams = q.params.current_subparams)
    (e_sub : p.params.subparams = q.params.subparams) (e_par : p.params.params = q.params.params)
    (e_len : p.params.len = q.params.len) (e_param : p.param = q.param)
    (e_raw : p.osc_raw.val = q.osc_raw.val) (e_op : p.osc_params = q.osc_params)
    (e_onp : p.osc_num_params = q.osc_num_params) (e_ign : p.ignoring = q.ignoring)
    (e_utf : p.utf8_parser = q.utf8_parser) : mp = mq := by
  obtain ⟨hst, _, hidx, _, hint, ⟨⟨hne, _, _, hfl, hsub⟩, hcur, _⟩, hparam, ⟨on, _, oraw, oparams⟩,
    hign, hutf⟩ := hp
  obtain ⟨hst', _, hidx', _, hint', ⟨⟨hne', _, _, hfl', hsub'⟩, hcur', _⟩, hparam', ⟨on', _, oraw', oparams'⟩,
    hign', hutf'⟩ := hq
  have f_state : mp.state = mq.state := by rw [← hst, ← hst', e_state]
  have f_int : mp.intermediates = mq.intermediates := by
    have hl : mp.intermediates.length = mq.intermediates.length := by rw [← hidx, ← hidx', e_idx]
    rw [← hint, ← hint', hl, e_int]
  have f_ign : mp.ignoring = mq.ignoring := by rw [← hign, ← hign', e_ign]
  have f_groups : mp.groups = mq.groups := by
    refine groups_unique mp.groups mq.groups (fun n => (p.params.subparams.val[n]?).map (·.val))
      hne hne' ?_ hsub ?_
    · rw [← hfl, ← hfl', e_par, e_len]
    · intro i g hg; rw [e_sub]; exact hsub' i g hg
  have f_open : mp.openLen = mq.openLen := by rw [← hcur, ← hcur', e_cur]
  have f_param : mp.param = mq.param := by rw [← hparam, ← hparam', e_param]
  have f_osc : mp.oscFields = mq.oscFields ∧ mp.oscCur = mq.oscCur := by
    refine osc_unique _ _ _ _ (by rw [← on, ← on', e_onp]) ?_ (by rw [← oraw, ← oraw', e_raw])
    intro i f f' hf hf'
    have a1 := oparams i f hf
    have a2 := oparams' i f' hf'
    rw [e_op, a2] at a1
    have := Option.some.inj a1
    simp only [Prod.mk.injEq] at this
    omega
  have f_utf : mp.utf8 = mq.utf8 := by rw [← hutf, ← hutf', e_utf]
  cases mp; cases mq
  simp only at f_state f_int f_ign f_groups f_open f_param f_osc f_utf
  rw [f_state, f_int, f_ign, f_groups, f_open, f_param, f_osc.1, f_osc.2, f_utf]


end AnstyleParseAdaptedProofs.ParserEq

namespace AnstyleParseAdaptedProofs
open ParserEq

/-- Soundness of the derived `PartialEq for Parser<C>` (adapted copy `Parser::eq_adapted`):
it always returns, and `true` implies equal abstract states, provided `C::eq` decides
equality and both parsers satisfy `Abs`. -/
theorem parserEqSound : Parser_eq_sound := by
  intro C acc eqC hdec p q mp mq hp hq
  obtain ⟨r1, h1, h1v⟩ := arrayEq_spec core.cmp.PartialEqU8 p.intermediates q.intermediates u8Ne
  obtain ⟨r2, h2, h2v⟩ := paramsEq_storage p.params q.params
  obtain ⟨r3, h3, h3v⟩ := vecEq_spec p.osc_raw q.osc_raw
  obtain ⟨r4, h4, h4v⟩ := oscLoop p.osc_params q.osc_params
  obtain ⟨r5, h5, h5v⟩ := hdec p.utf8_parser q.utf8_parser
  unfold Parser.eq_adapted
  simp only [stateEq_dec, h1, h2, h3, h4, bind_ok]
  split_ifs with c0 c1 c2 c3 c4 c5 c6 c7 c8
  · refine ⟨r5, h5, fun ht => ?_⟩
    obtain ⟨e_cur, e_sub, e_par, e_len⟩ := h2v.mp c3
    exact abs_eq_of_fields p q mp mq hp hq (by simpa using c0) (h1v.mp c1) c2 e_cur e_sub e_par
      e_len c4 (h3v c5) (h4v c6) c7 c8 (h5v.mp ht)
  all_goals exact ⟨false, rfl, fun h => absurd h (by simp)⟩

end AnstyleParseAdaptedProofs
