import Proofs.Sequences.Osc

/-!
# `Csi_sequence_spec` (adapted profile)

`CsiInv q m`: the parameter fields of `m` after the parameter bytes `q` (from a cleared
state). Before 32 values are stored, the stored groups are the `csiParams` groups of `q`
without the last value, which is held in `param`; afterwards the stored groups are the first
32 values (`takeValues 32`). `csiInv_step` preserves it for each byte `0x30..=0x3b`,
`csiInv_finish` relates `finishParams` to `csiParams`. `csi_tail` composes the one-step
theorem over the parameter bytes and the final byte.
-/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace AnstyleParseAdaptedProofs

theorem totalValues_append (A B : List (List Nat)) :
    totalValues (A ++ B) = totalValues A + totalValues B := by
  simp [totalValues]

theorem totalValues_single (g : List Nat) : totalValues [g] = g.length := by
  simp [totalValues]

theorem takeValues_zero (A : List (List Nat)) : takeValues 0 A = [] := by
  cases A <;> rfl

theorem takeValues_total (A : List (List Nat)) (hne : ∀ g ∈ A, g ≠ []) :
    takeValues (totalValues A) A = A := by
  induction A with
  | nil => rfl
  | cons g A ih =>
    have hg : g ≠ [] := hne g List.mem_cons_self
    have hpos : 0 < g.length := List.length_pos_iff.mpr hg
    have ih' := ih (fun g' h => hne g' (List.mem_cons_of_mem _ h))
    have ht : totalValues (g :: A) = g.length + totalValues A := by simp [totalValues]
    obtain ⟨k, hk⟩ : ∃ k, totalValues (g :: A) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    rw [hk, takeValues, if_pos (by omega)]
    have : k + 1 - g.length = totalValues A := by omega
    rw [this, ih']

theorem takeValues_append (A B : List (List Nat)) (n : Nat) (h : n ≤ totalValues A) :
    takeValues n (A ++ B) = takeValues n A := by
  induction A generalizing n with
  | nil =>
    have : n = 0 := by simp [totalValues] at h; omega
    subst this; rw [takeValues_zero, takeValues_zero]
  | cons g A ih =>
    cases n with
    | zero => rw [takeValues_zero, takeValues_zero]
    | succ k =>
      simp only [List.cons_append, takeValues]
      split
      · rw [ih]; simp [totalValues] at h ⊢; omega
      · rfl

theorem takeValues_extend (A : List (List Nat)) (g X : List Nat) (n : Nat)
    (h : n ≤ totalValues A + g.length) :
    takeValues n (A ++ [g ++ X]) = takeValues n (A ++ [g]) := by
  induction A generalizing n with
  | nil =>
    cases n with
    | zero => rw [takeValues_zero, takeValues_zero]
    | succ k =>
      simp only [List.nil_append, takeValues, List.length_append]
      simp [totalValues] at h
      by_cases hx : X = []
      · subst hx; simp
      · have hX : 0 < X.length := List.length_pos_iff.mpr hx
        rw [if_neg (by omega), List.take_append_of_le_length (by omega)]
        by_cases hg : g.length ≤ k + 1
        · rw [if_pos hg]; simp [takeValues, List.take_of_length_le hg]
        · rw [if_neg hg]
  | cons a A ih =>
    cases n with
    | zero => rw [takeValues_zero, takeValues_zero]
    | succ k =>
      simp only [List.cons_append, takeValues]
      split
      · rw [ih]; simp [totalValues] at h ⊢; omega
      · rfl

/-- Values of one `;`-group. -/
def grpVals (g : List Nat) : List Nat := (splitBy 0x3a g).map decimalSat

theorem grpVals_ne_nil (g : List Nat) : grpVals g ≠ [] := by
  simp [grpVals, splitBy_ne_nil]

theorem decimalSat_snoc (ds : List Nat) (c : Nat) :
    decimalSat (ds ++ [c]) = satDecimal (decimalSat ds) (c - 0x30) := by
  simp [decimalSat, List.foldl_append]

section
variable {C : Type}

/-- The CSI parameter state `m` after the parameter bytes `q` (from a cleared state). -/
def CsiInv (q : List Nat) (m : Model C) : Prop :=
  ∃ Qi ql Ri rl, splitBy 0x3b q = Qi ++ [ql] ∧ splitBy 0x3a ql = Ri ++ [rl] ∧
    (totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) ≤ 32 →
      m.ignoring = false ∧ m.param = decimalSat rl ∧
      (Ri = [] → m.groups = Qi.map grpVals ∧ m.openLen = 0) ∧
      (Ri ≠ [] → m.groups = Qi.map grpVals ++ [Ri.map decimalSat] ∧ m.openLen = Ri.length)) ∧
    (32 < totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) →
      totalValues m.groups = 32 ∧
      m.groups = takeValues 32 (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]))

theorem csiInv_nil (m : Model C) (h1 : m.groups = []) (h2 : m.openLen = 0) (h3 : m.param = 0)
    (h4 : m.ignoring = false) : CsiInv [] m := by
  refine ⟨[], [], [], [], rfl, rfl, fun _ => ⟨h4, by simp [h3, decimalSat], fun _ => ⟨h1, h2⟩,
    fun h => absurd rfl h⟩, fun h => by simp [totalValues, decimalSat] at h⟩

theorem groups_eq_full (Qi : List (List Nat)) (Ri : List (List Nat)) (rl : List Nat) (m : Model C)
    (hp : m.param = decimalSat rl)
    (h0 : Ri = [] → m.groups = Qi.map grpVals ∧ m.openLen = 0)
    (h1 : Ri ≠ [] → m.groups = Qi.map grpVals ++ [Ri.map decimalSat] ∧ m.openLen = Ri.length) :
    (if m.openLen = 0 then m.groups ++ [[m.param]] else appendToLast m.groups m.param) =
      Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]] ∧
    totalValues m.groups + 1 = totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) := by
  by_cases hR : Ri = []
  · obtain ⟨hg, ho⟩ := h0 hR
    subst hR
    simp [hg, ho, hp, totalValues]
  · obtain ⟨hg, ho⟩ := h1 hR
    have : Ri.length ≠ 0 := fun h => hR (List.eq_nil_of_length_eq_zero h)
    simp [hg, ho, hp, this, appendToLast, totalValues]
    omega

theorem csiInv_finish (q : List Nat) (m : Model C) (h : CsiInv q m) :
    (finishParams m).groups = (csiParams q).1 ∧ (finishParams m).ignoring = (csiParams q).2 := by
  obtain ⟨Qi, ql, Ri, rl, hq, hl, hA, hB⟩ := h
  have hG : (splitBy 0x3b q).map (fun g => (splitBy 0x3a g).map decimalSat) =
      Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]] := by
    rw [hq]; simp [grpVals, hl]
  simp only [csiParams, hG]
  generalize hGd : Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]] = G at hA hB
  by_cases hle : totalValues G ≤ 32
  · obtain ⟨hi, hp, h0, h1⟩ := hA hle
    have hgf := groups_eq_full Qi Ri rl m hp h0 h1
    rw [hGd] at hgf
    have hne : totalValues m.groups ≠ 32 := by omega
    simp [finishParams, hne, closeValue, hgf.1, hle, hi]
  · obtain ⟨ht, hg⟩ := hB (by omega)
    rw [finishParams, if_pos ht]
    simp [hle, hg]

theorem csiInv_step (q : List Nat) (m : Model C) (c : Nat) (h : CsiInv q m) (hc1 : 0x30 ≤ c)
    (hc2 : c ≤ 0x3b) : CsiInv (q ++ [c]) (actionPure m .Param c none).2.1 := by
  obtain ⟨Qi, ql, Ri, rl, hq, hl, hA, hB⟩ := h
  have hgq : grpVals ql = Ri.map decimalSat ++ [decimalSat rl] := by simp [grpVals, hl]
  have hneQ : ∀ g ∈ Qi.map grpVals, g ≠ [] := by
    intro g hg; obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg; exact grpVals_ne_nil g'
  have hneG : ∀ g ∈ Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]], g ≠ [] := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hneQ g hg
    · simp at hg; simp [hg]
  have hTG : totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) =
      totalValues (Qi.map grpVals) + (Ri.map decimalSat).length + 1 := by
    simp [totalValues]; omega
  generalize hGd : Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]] = G at hA hB hneG hTG
  have hBm : 32 < totalValues G → (actionPure m .Param c none).2.1 = { m with ignoring := true } := by
    intro hgt
    have ht := (hB hgt).1
    simp [actionPure, ht]
  by_cases h3b : c = 0x3b
  · subst h3b
    have hs : splitBy 0x3b (q ++ [0x3b]) = (Qi ++ [ql]) ++ [[]] := by
      rw [splitBy_snoc' _ _ _ _ _ hq, if_pos rfl]
    have hG' : (Qi ++ [ql]).map grpVals ++ [([] : List (List Nat)).map decimalSat ++ [decimalSat []]]
        = G ++ [[0]] := by
      rw [← hGd]; simp [hgq, decimalSat]
    refine ⟨Qi ++ [ql], [], [], [], hs, rfl, ?_, ?_⟩ <;> rw [hG']
    · intro hle
      have hle' : totalValues G ≤ 32 := by
        simp only [totalValues_append, totalValues_single, List.length_singleton] at hle; omega
      obtain ⟨hi, hp, h0, h1⟩ := hA hle'
      have hgf := groups_eq_full Qi Ri rl m hp h0 h1
      rw [hGd] at hgf
      have hne32 : totalValues m.groups ≠ 32 := by omega
      simp only [actionPure, hne32, if_false, ite_true]
      refine ⟨hi, by simp [decimalSat], fun _ => ⟨?_, rfl⟩, fun h => absurd rfl h⟩
      simp only [closeValue, hgf.1, List.map_append, List.map_singleton, hgq]
      exact hGd.symm
    · intro hgt
      have hgt0 : 32 ≤ totalValues G := by
        simp only [totalValues_append, totalValues_single, List.length_singleton] at hgt; omega
      by_cases hle : totalValues G ≤ 32
      · obtain ⟨hi, hp, h0, h1⟩ := hA hle
        have hgf := groups_eq_full Qi Ri rl m hp h0 h1
        rw [hGd] at hgf
        have hne32 : totalValues m.groups ≠ 32 := by omega
        have h32 : totalValues G = 32 := by omega
        simp only [actionPure, hne32, if_false, ite_true]
        simp only [closeValue, hgf.1]
        refine ⟨h32, ?_⟩
        rw [takeValues_append G _ 32 (by omega)]
        conv => rhs; rw [← h32]
        rw [takeValues_total _ hneG]
      · rw [hBm (by omega)]
        obtain ⟨ht, hg⟩ := hB (by omega)
        refine ⟨ht, ?_⟩
        show m.groups = _
        rw [hg, takeValues_append G _ 32 (by omega)]
  subst hGd
  have hs : splitBy 0x3b (q ++ [c]) = Qi ++ [ql ++ [c]] := by
    rw [splitBy_snoc' _ _ _ _ _ hq, if_neg h3b]
  by_cases h3a : c = 0x3a
  · subst h3a
    have hs2 : splitBy 0x3a (ql ++ [0x3a]) = (Ri ++ [rl]) ++ [[]] := by
      rw [splitBy_snoc' _ _ _ _ _ hl, if_pos rfl]
    have hG' : (Qi.map grpVals ++ [(Ri ++ [rl]).map decimalSat ++ [decimalSat []]]) =
        Qi.map grpVals ++ [(Ri.map decimalSat ++ [decimalSat rl]) ++ [0]] := by
      simp [decimalSat]
    refine ⟨Qi, ql ++ [0x3a], Ri ++ [rl], [], hs, hs2, ?_, ?_⟩ <;> rw [hG']
    · intro hle
      have hle' : totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) ≤ 32 := by
        simp [totalValues] at hle ⊢; omega
      obtain ⟨hi, hp, h0, h1⟩ := hA hle'
      have hgf := groups_eq_full Qi Ri rl m hp h0 h1
      have hne32 : totalValues m.groups ≠ 32 := by omega
      simp only [actionPure, hne32, if_false, ite_true, show (0x3a : Nat) ≠ 0x3b by decide]
      refine ⟨hi, by simp [decimalSat], fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩
      · simp [extendValue, hgf.1]
      · by_cases hR : Ri = []
        · simp [extendValue, (h0 hR).2, hR]
        · simp [extendValue, (h1 hR).2]
    · intro hgt
      by_cases hle : totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) ≤ 32
      · obtain ⟨hi, hp, h0, h1⟩ := hA hle
        have hgf := groups_eq_full Qi Ri rl m hp h0 h1
        have hne32 : totalValues m.groups ≠ 32 := by omega
        have h32 : totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) = 32 := by
          simp [totalValues] at hgt hle ⊢; omega
        simp only [actionPure, hne32, if_false, ite_true, show (0x3a : Nat) ≠ 0x3b by decide]
        simp only [extendValue, hgf.1]
        refine ⟨h32, ?_⟩
        rw [takeValues_extend _ _ _ _ (by simp [totalValues] at h32 ⊢; omega)]
        conv => rhs; rw [← h32]
        rw [takeValues_total _ hneG]
      · rw [hBm (by omega)]
        obtain ⟨ht, hg⟩ := hB (by omega)
        refine ⟨ht, ?_⟩
        show m.groups = _
        rw [hg]
        exact (takeValues_extend (Qi.map grpVals) (Ri.map decimalSat ++ [decimalSat rl]) [0] 32
          (by simp [totalValues] at hle ⊢; omega)).symm
  · have hs2 : splitBy 0x3a (ql ++ [c]) = Ri ++ [rl ++ [c]] := by
      rw [splitBy_snoc' _ _ _ _ _ hl, if_neg h3a]
    have hc3 : c < 0x3a := by omega
    refine ⟨Qi, ql ++ [c], Ri, rl ++ [c], hs, hs2, ?_, ?_⟩
    · intro hle
      have hle' : totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) ≤ 32 := by
        simp [totalValues] at hle ⊢; omega
      obtain ⟨hi, hp, h0, h1⟩ := hA hle'
      have hgf := groups_eq_full Qi Ri rl m hp h0 h1
      have hne32 : totalValues m.groups ≠ 32 := by omega
      simp only [actionPure, hne32, if_false, h3b, h3a]
      exact ⟨hi, by simp [decimalSat_snoc, hp], h0, h1⟩
    · intro hgt
      have hgt' : 32 < totalValues (Qi.map grpVals ++ [Ri.map decimalSat ++ [decimalSat rl]]) := by
        simp [totalValues] at hgt ⊢; omega
      rw [hBm hgt']
      obtain ⟨ht, hg⟩ := hB hgt'
      refine ⟨ht, ?_⟩
      show m.groups = _
      have hle32 : 32 ≤ totalValues (Qi.map grpVals) + (Ri.map decimalSat).length := by
        simp [totalValues] at hgt' ⊢; omega
      rw [hg, takeValues_extend (Qi.map grpVals) (Ri.map decimalSat) [decimalSat rl] 32 hle32,
        takeValues_extend (Qi.map grpVals) (Ri.map decimalSat) [decimalSat (rl ++ [c])] 32 hle32]

end

/-! ## CSI table entries and step models -/

theorem tr_csi_param (n : Nat) (h1 : 0x30 ≤ n) (h2 : n ≤ 0x3b) :
    specTransition .CsiEntry n = (.CsiParam, .Param) ∧
    specTransition .CsiParam n = (.Anywhere, .Param) := by
  have : ∀ n < 256, 0x30 ≤ n → n ≤ 0x3b → specTransition .CsiEntry n = (.CsiParam, .Param) ∧
      specTransition .CsiParam n = (.Anywhere, .Param) := by decide +kernel
  exact this n (by omega) h1 h2

theorem tr_csi_final (n : Nat) (h1 : 0x40 ≤ n) (h2 : n ≤ 0x7e) :
    specTransition .CsiEntry n = (.Ground, .CsiDispatch) ∧
    specTransition .CsiParam n = (.Ground, .CsiDispatch) := by
  have : ∀ n < 256, 0x40 ≤ n → n ≤ 0x7e →
      specTransition .CsiEntry n = (.Ground, .CsiDispatch) ∧
      specTransition .CsiParam n = (.Ground, .CsiDispatch) := by decide +kernel
  exact this n (by omega) h1 h2

section
variable {C : Type}

theorem param_keeps (m : Model C) (c : Nat) :
    (actionPure m .Param c none).2.1.state = m.state ∧
    (actionPure m .Param c none).2.1.intermediates = m.intermediates ∧
    (actionPure m .Param c none).2.1.utf8 = m.utf8 ∧
    (actionPure m .Param c none).1 = [] ∧ (actionPure m .Param c none).2.2 = false := by
  simp only [actionPure]
  split
  · simp
  split
  · simp [closeValue]
  split
  · simp [extendValue]
  · simp

theorem spec_csi_entry (m : Model C) (hg : m.state = .Escape) :
    specPureRelease m 0x5b none = ([], { clearPure m with state := .CsiEntry }) := by
  rw [specPureRelease_eq m _ none .CsiEntry .Nop (by simp [hg]) (by rw [hg]; exact tr_escape_csi)]
  simp [exitPure, hg, actionPure, entryPure]

theorem spec_param (m : Model C) (hs : m.state = .CsiEntry ∨ m.state = .CsiParam) (c : Nat)
    (h1 : 0x30 ≤ c) (h2 : c ≤ 0x3b) :
    specPureRelease m c none = ([], { (actionPure m .Param c none).2.1 with state := .CsiParam }) := by
  obtain ⟨hs1, -, -, hc, hp⟩ := param_keeps m c
  rcases hs with hs | hs
  · rw [specPureRelease_eq m _ none .CsiParam .Param (by simp [hs])
      (by rw [hs]; exact (tr_csi_param c h1 h2).1)]
    simp only [exitPure, hs, entryPure, List.nil_append, List.append_nil]
    simp [hc]
  · rw [specPureRelease_eq m _ none .Anywhere .Param (by simp [hs])
      (by rw [hs]; exact (tr_csi_param c h1 h2).2)]
    simp only [if_pos, hc, hp, Bool.false_eq_true, ite_false, ite_true]
    rw [← hs, ← hs1]

theorem spec_final (m : Model C) (hs : m.state = .CsiEntry ∨ m.state = .CsiParam) (f : Nat)
    (h1 : 0x40 ≤ f) (h2 : f ≤ 0x7e) :
    specPureRelease m f none =
      ([.csiDispatch (finishParams m).groups (finishParams m).intermediates
        (finishParams m).ignoring f], { finishParams m with state := .Ground }) := by
  have htr : specTransition m.state f = (.Ground, .CsiDispatch) := by
    rcases hs with hs | hs <;> rw [hs]
    · exact (tr_csi_final f h1 h2).1
    · exact (tr_csi_final f h1 h2).2
  rw [specPureRelease_eq m _ none .Ground .CsiDispatch (by rcases hs with hs | hs <;> simp [hs]) htr]
  rcases hs with hs | hs <;> simp [exitPure, hs, actionPure, entryPure]

theorem finish_keeps (m : Model C) :
    (finishParams m).intermediates = m.intermediates ∧ (finishParams m).utf8 = m.utf8 := by
  simp only [finishParams]; split <;> simp [closeValue]

end

section
variable {C P K : Type} (acc : CharAccumulator C) (perf : Perform P) (bc : ByteCharAdapted K)

theorem csi_tail (f : Std.U8) (hf1 : 0x40 ≤ f.val) (hf2 : f.val ≤ 0x7e) :
    ∀ (r : List Std.U8) (q : List Nat) (p : Parser C) (m : Model C) (x : P), Abs p m →
      (m.state = .CsiEntry ∨ m.state = .CsiParam) → CsiInv q m →
      (∀ c ∈ r, 0x30 ≤ c.val ∧ c.val ≤ 0x3b) →
      ∃ act p' m', AllMatch [act]
          [.csiDispatch (csiParams (q ++ r.map (·.val))).1 m.intermediates
            (csiParams (q ++ r.map (·.val))).2 f.val] ∧
        Abs p' m' ∧ m'.state = .Ground ∧ m'.utf8 = m.utf8 ∧
        runAdvance acc perf bc p x (r ++ [f]) = (do
          let y ← replay perf x [act]
          ok (p', y)) := by
  intro r
  induction r with
  | nil =>
    intro q p m x habs hs hinv _
    have hsp := spec_final m hs f.val hf1 hf2
    have hu : m.state ≠ .Utf8 := by rcases hs with hs | hs <;> simp [hs]
    have hA : (specTransition m.state f.val).2 = .CsiDispatch := by
      rcases hs with hs | hs <;> rw [hs]
      · rw [(tr_csi_final f.val hf1 hf2).1]
      · rw [(tr_csi_final f.val hf1 hf2).2]
    obtain ⟨act, p', hm, ha, heq⟩ := step_one acc perf bc p m x f habs hu
      (by rw [hA]; decide) (by rw [hA]; decide) (fun h => absurd (hA.symm.trans h) (by decide))
      _ (by rw [hsp])
    obtain ⟨hg, hi⟩ := csiInv_finish q m hinv
    obtain ⟨hint, hutf⟩ := finish_keeps m
    refine ⟨act, p', _, ⟨?_, trivial⟩, ha, by rw [hsp], by rw [hsp]; exact hutf, ?_⟩
    · rw [List.map_nil, List.append_nil, ← hg, ← hi, ← hint]; exact hm
    · rw [List.nil_append, runAdvance_single, heq]
  | cons c r ih =>
    intro q p m x habs hs hinv hr
    obtain ⟨hc1, hc2⟩ := hr c List.mem_cons_self
    have hsp := spec_param m hs c.val hc1 hc2
    have hu : m.state ≠ .Utf8 := by rcases hs with hs | hs <;> simp [hs]
    have hA : (specTransition m.state c.val).2 = .Param := by
      rcases hs with hs | hs <;> rw [hs]
      · rw [(tr_csi_param c.val hc1 hc2).1]
      · rw [(tr_csi_param c.val hc1 hc2).2]
    obtain ⟨p1, ha1, he1⟩ := step_silent acc perf bc p m x c habs hu
      (by rw [hA]; decide) (by rw [hA]; decide) (fun h => absurd (hA.symm.trans h) (by decide))
      (by rw [hsp])
    rw [hsp] at ha1
    obtain ⟨-, hint, hutf, -, -⟩ := param_keeps m c.val
    obtain ⟨act, p', m', h1, h2, h3, h4, h5⟩ := ih (q ++ [c.val]) p1
      { (actionPure m .Param c.val none).2.1 with state := .CsiParam } x ha1 (Or.inr rfl)
      (csiInv_step q m c.val hinv hc1 hc2) (fun c h => hr c (List.mem_cons_of_mem _ h))
    refine ⟨act, p', m', ?_, h2, h3, h4.trans hutf, ?_⟩
    · have : q ++ (c :: r).map (·.val) = (q ++ [c.val]) ++ r.map (·.val) := by simp
      rw [this, ← hint]; exact h1
    · rw [List.cons_append, runAdvance_silent acc perf bc p p1 x c _ he1]; exact h5

end

theorem csi_sequence_spec : Csi_sequence_spec := by
  intro C P K acc perf bc p m x ps f habs hg hps hf1 hf2
  have h27 : (27#u8 : Std.U8).val = 0x1b := by simp
  have h91 : (91#u8 : Std.U8).val = 0x5b := by simp
  obtain ⟨p1, ha1, he1⟩ := step_nop_silent acc perf bc p m x 27#u8 habs (by simp [hg])
    (by rw [hg, h27, tr_ground_esc]) (by rw [h27, spec_esc m hg])
  rw [h27, spec_esc m hg] at ha1
  obtain ⟨p2, ha2, he2⟩ := step_nop_silent acc perf bc p1 _ x 91#u8 ha1 (by simp)
    (by rw [h91]; exact congrArg Prod.snd tr_escape_csi) (by rw [h91, spec_csi_entry _ rfl])
  rw [h91, spec_csi_entry _ rfl] at ha2
  obtain ⟨act, p', m', h1, h2, h3, h4, h5⟩ := csi_tail acc perf bc f hf1 hf2 ps [] p2 _ x ha2
    (Or.inl rfl) (csiInv_nil _ rfl rfl rfl rfl) hps
  refine ⟨act, p', m', by simpa [clearPure] using h1, h2, h3, ?_, ?_⟩
  · rw [h4]; simp [clearPure]
  · rw [show [27#u8, 91#u8] ++ ps ++ [f] = 27#u8 :: 91#u8 :: (ps ++ [f]) by simp,
      runAdvance_silent acc perf bc p p1 x _ _ he1, runAdvance_silent acc perf bc p1 p2 x _ _ he2]
    exact h5
end AnstyleParseAdaptedProofs
