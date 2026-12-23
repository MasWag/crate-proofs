/-
  Adapted profile: `decode_mut_adapted` on arbitrary input for the standard constants without
  padding, wrapping or ignored characters (`plainUnpadded`, 12 constants): C-DEC-MUT-OK,
  C-DEC-MUT-ERR (strong form), C-DEC-ERR-POS and C-DEC-PARTIAL; and C-DEC-CANON with the
  model lemma M-DEC-CANON for the 6 canonical constants. Subjects are the adapted bodies.
-/
import Proofs.DecodeErrImpl
import Proofs.DecodeApi
import Proofs.ApiConsts
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- Model kind of a release `DecodeKind`. -/
def kindOf : DecodeKind → Kind
  | .Length => .length
  | .Symbol => .symbol
  | .Trailing => .trailing
  | .Padding => .padding

theorem findIdx_congr {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = q x) → l.findIdx? p = l.findIdx? q := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [List.findIdx?_cons, List.findIdx?_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem classify_plain (P : Params) (hpad : P.pad = none) (hign : P.ignored = []) (c : Nat) :
    P.classify c = match indexOf? P.symbols (P.translate c) with
      | some v => .symbol v
      | none => .invalid := by
  unfold Params.classify Params.classifyBase
  cases indexOf? P.symbols (P.translate c) <;> simp [hpad, hign]

/-- Values-table entry of a character, computed from the model's classification. -/
def cdig (P : Params) (c : Nat) : Nat := classByte (P.classify c)

theorem pow_bit_le {P : Params} {e : Slice Std.U8} (F : Facts e P) : 2 ^ P.bit ≤ 64 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) F.bit_hi; simpa using this

theorem Facts.cdig_facts {e : Slice Std.U8} {P : Params} (F : Facts e P) (hpad : P.pad = none)
    (hign : P.ignored = []) (c : Nat) (hc : c < 256) :
    (indexOf? P.symbols (P.translate c)).isNone = badD P.bit (cdig P c) ∧
    ((indexOf? P.symbols (P.translate c)).isSome = true →
      mdig P.symbols (P.translate c) = cdig P c) := by
  have h64 := pow_bit_le F
  have hcl := classify_plain P hpad hign c
  simp only [cdig]
  cases h : indexOf? P.symbols (P.translate c) with
  | none =>
    rw [h] at hcl
    refine ⟨?_, fun h' => by simp at h'⟩
    rw [hcl]; simp only [Option.isNone_none, classByte, badD]
    exact (decide_eq_true (by omega)).symm
  | some v =>
    rw [h] at hcl
    have hv : v < 2 ^ P.bit := by
      have := F.symlt c hc; rw [hcl] at this; simpa using this
    refine ⟨?_, fun _ => ?_⟩
    · rw [hcl]; simp only [Option.isNone_some, classByte, badD]
      exact (decide_eq_false (by omega)).symm
    · rw [hcl]; simp [mdig, h, classByte]

/-- A character whose values-table entry is a symbol value is classified as a symbol. -/
theorem Facts.symbol_of_good {e : Slice Std.U8} {P : Params} (F : Facts e P) (c : Nat)
    (h : cdig P c < 2 ^ P.bit) : ∃ v, P.classify c = .symbol v := by
  have h64 := pow_bit_le F
  unfold cdig at h
  cases hcl : P.classify c with
  | symbol v => exact ⟨v, rfl⟩
  | _ => rw [hcl] at h; simp [classByte] at h; omega

/-- A character whose values-table entry is not below `2^b` is not a symbol. -/
theorem Facts.not_symbol_of_bad {e : Slice Std.U8} {P : Params} (F : Facts e P) (c : Nat)
    (hc : c < 256) (h : 2 ^ P.bit ≤ cdig P c) : ∀ v, P.classify c ≠ .symbol v := by
  intro v hcl
  have hs := F.symlt c hc
  unfold cdig at h
  rw [hcl] at hs h
  simp [classByte] at hs h; omega

/-- The model on an ignore-free unpadded encoding, through values-table entries. -/
theorem model_plain {e : Slice Std.U8} {P : Params} (F : Facts e P) (hpad : P.pad = none)
    (hign : P.ignored = []) (s : List Nat) (hs : ∀ c ∈ s, c < 256)
    (hv : validUnpadLen P.bit s.length = true) :
    P.decode s = match (s.map (cdig P)).findIdx? (badD P.bit) with
      | some j => .err .symbol j
      | none =>
        if P.ctbEff && (trailD P.bit P.msb (s.map (cdig P))).any id then .err .trailing (s.length - 1)
        else .ok (bytesD P.bit P.msb (s.map (cdig P))) := by
  unfold Params.decode DataEncodingSpec.decode
  simp only [hpad, List.length_map, hv, ite_true]
  rw [decodeRun_eq, List.findIdx?_map, List.findIdx?_map,
    findIdx_congr ((fun c => (indexOf? P.symbols c).isNone) ∘ P.translate) ((badD P.bit) ∘ cdig P) s
      (fun c hc => by simp only [Function.comp]; exact (F.cdig_facts hpad hign c (hs c hc)).1)]
  cases hf : s.findIdx? (badD P.bit ∘ cdig P) with
  | some j => simp
  | none =>
    have hm : (s.map P.translate).map (mdig P.symbols) = s.map (cdig P) := by
      rw [List.map_map]; apply List.map_congr_left; intro c hc
      have h := F.cdig_facts hpad hign c (hs c hc)
      apply h.2
      have hn := List.findIdx?_eq_none_iff.mp hf c hc
      simp only [Function.comp] at hn
      rw [← h.1] at hn
      simpa using hn
    simp only [List.length_map, hm, Nat.zero_add]

theorem decodeOpt_plain (P : Params) (hign : P.ignored = []) (s : List Nat) :
    P.decodeOpt s = match P.decode s with
      | .ok o => some o
      | .err _ _ => none := by
  unfold Params.decodeOpt
  have : ((s.map P.translate).filter fun c => !P.ignored.contains c) = s.map P.translate := by
    simp [hign]
  rw [this]; rfl

theorem getElem!_take' (l : List Nat) (n k : Nat) (hk : k < n) : (l.take n)[k]! = l[k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, hk]

/-- C-DEC-PARTIAL side conditions for a prefix of `K` full blocks without bad digits. -/
theorem partial_facts {e : Slice Std.U8} {P : Params} (F : Facts e P) (hpad : P.pad = none)
    (hign : P.ignored = []) (s : List Nat) (hs : ∀ c ∈ s, c < 256) (K : Nat)
    (hK : K * decLen P.bit ≤ s.length)
    (hg : ∀ k < K * decLen P.bit, (s.map (cdig P))[k]! < 2 ^ P.bit) :
    (∃ m', P.decodeLen (K * decLen P.bit) = .ok m' ∧ K * encLen P.bit ≤ m') ∧
    P.decodeOpt (s.take (K * decLen P.bit)) =
      some (bytesD P.bit P.msb ((s.map (cdig P)).take (K * decLen P.bit))) := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hs8 := (block_sizes P.bit h1 h2).1
  have hKb : K * decLen P.bit * P.bit = 8 * (K * encLen P.bit) := by
    rw [Nat.mul_assoc, Nat.mul_comm (decLen P.bit), ← hs8]; ring
  have hval : validUnpadLen P.bit (K * decLen P.bit) = true := by
    unfold validUnpadLen; rw [hKb]; simp; omega
  constructor
  · refine ⟨K * decLen P.bit * P.bit / 8, ?_, ?_⟩
    · unfold Params.decodeLen; simp [hpad, hval]
    · rw [hKb]; simp
  · rw [decodeOpt_plain P hign]
    have hst : (s.take (K * decLen P.bit)).length = K * decLen P.bit := by rw [List.length_take]; omega
    rw [model_plain F hpad hign _ (fun c hc => hs c (List.mem_of_mem_take hc)) (by rw [hst]; exact hval),
      List.map_take]
    have hnone : ((s.map (cdig P)).take (K * decLen P.bit)).findIdx? (badD P.bit) = none :=
      findIdx_none _ _ (fun k hk => by
        rw [getElem!_take' _ _ _ (by simp at hk; omega)]; exact hg k (by simp at hk; omega))
    have htr : trailD P.bit P.msb ((s.map (cdig P)).take (K * decLen P.bit)) = [] :=
      (trailD_full P.bit h1 h2 P.msb _ K
        (by rw [List.length_take, List.length_map, Nat.mul_comm (decLen P.bit) K]; omega)).1
    rw [hnone]
    simp [htr]

theorem plain_decodeLen (P : Params) (hplain : plainUnpadded P = true) (L m : Nat)
    (h : P.decodeLen L = .ok m) : validUnpadLen P.bit L = true ∧ m = L * P.bit / 8 := by
  simp only [plainUnpadded, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hplain
  obtain ⟨⟨hpad, hwr⟩, hign⟩ := hplain
  have hig : P.ignored = [] := by simp [Params.ignored, hign, hwr]
  unfold Params.decodeLen at h
  simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false] at h
  by_cases hv : validUnpadLen P.bit L = true
  · simp only [hv, ite_true, LenResult.ok.injEq] at h; exact ⟨hv, h.symm⟩
  · simp [hv] at h

/-! ## `decode_mut_adapted` for unpadded ignore-free tables -/

theorem decode_mut_plain_generic {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (hplain : plainUnpadded P = true) (hctb : P.ctbEff = true)
    (input output : Slice Std.U8) (hl : input.length ≤ Usize.max / 8)
    (hdl : P.decodeLen input.length = .ok output.length) :
    adapted.Encoding.decode_mut_adapted e input output ⦃ res =>
      basePost P.bit P.msb ((vals input).map (cdig P)) input.length res ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  simp only [plainUnpadded, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hplain
  obtain ⟨⟨hpad, hwr⟩, hign⟩ := hplain
  have hig : P.ignored = [] := by simp [Params.ignored, hign, hwr]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hv : validUnpadLen P.bit input.length = true := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false] at hdl
    by_contra h
    simp [h] at hdl
  have ho : output.length = input.length * P.bit / 8 := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hv, ite_true] at hdl
    simp only [LenResult.ok.injEq] at hdl
    exact hdl.symm
  have hval : input.length * P.bit % 8 < P.bit := by simpa [validUnpadLen] using hv
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv]; exact hl)); intro r hr
  unfold Params.decodeLen at hr
  simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hilv, hv, ite_true] at hr
  cases r with
  | Err _ => simp [lenRel] at hr
  | Ok n =>
    simp only [lenRel] at hr
    have hn : n = Slice.len output := by
      apply UScalar.eq_of_val_eq; rw [hr, ← ho]; simp [Slice.len, Slice.length]
    simp only [adapted.ok_eq_a, hn, decide_true, bind_ok, massert, ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    have hos : core.option.Option.is_some o = false := by
      rw [hpad] at ho'; cases o <;> simp_all
    apply WP.spec_bind F.has_ignore_spec; intro hi hhi
    have hif : hi = false := by
      rw [hhi]; simp [tableTail, hwr, hig]
    apply WP.spec_bind F.ctb_spec; intro c hc
    apply WP.spec_bind F.val_a_spec; intro vt hvt
    rw [hos, hif]
    unfold adapted.decode_wrap_mut_a adapted.decode_pad_mut_a
    simp only [Bool.false_eq_true, ite_false]
    rw [hc, hctb]
    have hdig : digits vt input = (vals input).map (cdig P) := by
      unfold digits; apply List.map_congr_left; intro x hx; unfold vtf cdig
      exact hvt x (vals_lt input x hx)
    rw [← hb] at hval ho
    have := decode_base_mut_a_gen b m vt (by omega) (by omega) input output hval ho hl
    rw [hdig, hb] at this
    rw [hm] at this ⊢
    exact this

/-- Contracts C-DEC-MUT-OK, C-DEC-MUT-ERR, C-DEC-ERR-POS and C-DEC-PARTIAL for one run
(`input` is `⟦input⟧`, `outLen` the output buffer length). -/
def decSpec (P : Params) (input : List Nat) (outLen : Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  (∀ x, P.decode input = .ok x → ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧
    n.val = x.length ∧ n.val = outLen ∧ vals res.2 = x) ∧
  (∀ k q, P.decode input = .err k q → ∃ p : DecodePartial, res.1 = core.result.Result.Err p ∧
    p.error.position.val = q ∧ kindOf p.error.kind = k ∧ k ≠ .length) ∧
  (∀ n : Std.Usize, res.1 = core.result.Result.Ok n →
    ∃ x, P.decode input = .ok x ∧ n.val = x.length ∧ vals res.2 = x) ∧
  (∀ p : DecodePartial, res.1 = core.result.Result.Err p →
    (∃ k q, P.decode input = .err k q) ∧
    p.error.position.val < input.length ∧
    (p.error.kind = .Symbol → ∀ v, P.classify (input.getD p.error.position.val 0) ≠ .symbol v) ∧
    (p.error.kind = .Trailing →
      (∃ v, P.classify (input.getD p.error.position.val 0) = .symbol v) ∧ P.ctbEff = true) ∧
    (p.error.kind = .Padding → P.classify (input.getD p.error.position.val 0) = .padding) ∧
    (p.error.kind = .Length → P.ignored ≠ []) ∧
    p.read.val ≤ p.error.position.val ∧
    (∃ m', P.decodeLen p.read.val = .ok m' ∧ p.written.val ≤ m') ∧
    P.decodeOpt (input.take p.read.val) = some ((vals res.2).take p.written.val))

theorem map_getElem!_eq (f : Nat → Nat) (l : List Nat) (j : Nat) (hj : j < l.length) :
    (l.map f)[j]! = f (l.getD j 0) := by
  simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, hj]

theorem decode_mut_plain_spec {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (hplain : plainUnpadded P = true) (hctb : P.ctbEff = true)
    (input output : Slice Std.U8) (hl : input.length ≤ Usize.max / 8)
    (hdl : P.decodeLen input.length = .ok output.length) :
    ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
      decSpec P (vals input) output.length res := by
  obtain ⟨res, hres, hpost⟩ := spec_result_ok (decode_mut_plain_generic F hplain hctb input output hl hdl)
  refine ⟨res, hres, ?_⟩
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hsz := block_sizes P.bit h1 h2
  have hdpos : 0 < decLen P.bit := by
    rcases Nat.eq_zero_or_pos (decLen P.bit) with h | h
    · have := hsz.1; rw [h, Nat.mul_zero] at this; omega
    · exact h
  have hplain' := hplain
  simp only [plainUnpadded, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hplain'
  obtain ⟨⟨hpad, hwr⟩, hign⟩ := hplain'
  have hig : P.ignored = [] := by simp [Params.ignored, hign, hwr]
  have hv : validUnpadLen P.bit input.length = true := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false] at hdl
    by_contra h
    simp [h] at hdl
  have ho : output.length = input.length * P.bit / 8 := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hv, ite_true] at hdl
    simp only [LenResult.ok.injEq] at hdl
    exact hdl.symm
  have hval : input.length * P.bit % 8 < P.bit := by simpa [validUnpadLen] using hv
  have hs := vals_lt input
  have hsl : (vals input).length = input.length := vals_length input
  have hm := model_plain F hpad hig (vals input) hs (by rw [hsl]; exact hv)
  rw [hctb, Bool.true_and] at hm
  have hdsl : ((vals input).map (cdig P)).length = input.length := by simp [hsl]
  obtain ⟨b1, b2, b3⟩ := hpost
  have hgetD : ∀ j < input.length, ((vals input).map (cdig P))[j]! = cdig P ((vals input).getD j 0) :=
    fun j hj => map_getElem!_eq _ _ _ (by rw [hsl]; exact hj)
  have hgetD_lt : ∀ j, (vals input).getD j 0 < 256 := by
    intro j
    by_cases hj : j < (vals input).length
    · rw [List.getD_eq_getElem _ _ hj]; exact hs _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  cases hfi : ((vals input).map (cdig P)).findIdx? (badD P.bit) with
  | some j =>
    rw [hfi] at hm
    obtain ⟨p, hp, hpos, hkind, hread, hwrit, htake⟩ := b1 j hfi
    obtain ⟨hjL, hjbad, hjgood⟩ := findIdx_some_lt _ _ j hfi
    rw [hdsl] at hjL
    refine ⟨fun x hx => (by rw [hm] at hx; cases hx), ?_, fun n hn => (by rw [hp] at hn; cases hn), ?_⟩
    · intro k q hkq
      rw [hm] at hkq
      simp only [DecodeResult.err.injEq] at hkq
      obtain ⟨rfl, rfl⟩ := hkq
      exact ⟨p, hp, hpos, by rw [hkind]; rfl, by decide⟩
    · intro p' hp'
      rw [hp] at hp'
      simp only [core.result.Result.Err.injEq] at hp'
      subst hp'
      have hK : j / decLen P.bit * decLen P.bit ≤ j := Nat.div_mul_le_self _ _
      obtain ⟨hpl1, hpl2⟩ := partial_facts F hpad hig (vals input) hs (j / decLen P.bit)
        (by rw [hsl]; omega) (fun k hk => hjgood k (by omega))
      refine ⟨⟨_, _, hm⟩, by rw [hpos, hsl]; exact hjL, ?_, fun h => (by rw [hkind] at h; cases h),
        fun h => (by rw [hkind] at h; cases h), fun h => (by rw [hkind] at h; cases h),
        by rw [hread, hpos]; exact hK, ?_, ?_⟩
      · intro _
        rw [hpos]
        apply F.not_symbol_of_bad _ (hgetD_lt j)
        rw [← hgetD j hjL]; exact hjbad
      · rw [hread, hwrit]; exact hpl1
      · rw [htake, hread, hpl2]
  | none =>
    have hall := (findIdx_none_iff _ _).mp hfi
    rw [hfi] at hm
    simp only at hm
    cases hany : (trailD P.bit P.msb ((vals input).map (cdig P))).any id with
    | true =>
      rw [hany] at hm
      simp only [ite_true] at hm
      obtain ⟨p, hp, hpos, hkind, hread, hwrit, htake⟩ := b2 hfi hany
      have hL0 : 0 < input.length := by
        rcases Nat.eq_zero_or_pos input.length with h | h
        · exfalso
          have : (vals input).map (cdig P) = [] := by
            apply List.eq_nil_of_length_eq_zero; rw [hdsl, h]
          rw [this] at hany
          simp [trailD, bitsD] at hany
        · exact h
      refine ⟨fun x hx => (by rw [hm] at hx; cases hx), ?_, fun n hn => (by rw [hp] at hn; cases hn), ?_⟩
      · intro k q hkq
        rw [hm] at hkq
        simp only [DecodeResult.err.injEq] at hkq
        obtain ⟨rfl, rfl⟩ := hkq
        exact ⟨p, hp, by rw [hpos, hsl], by rw [hkind]; rfl, by decide⟩
      · intro p' hp'
        rw [hp] at hp'
        simp only [core.result.Result.Err.injEq] at hp'
        subst hp'
        have hK : (input.length - 1) / decLen P.bit * decLen P.bit ≤ input.length - 1 :=
          Nat.div_mul_le_self _ _
        obtain ⟨hpl1, hpl2⟩ := partial_facts F hpad hig (vals input) hs ((input.length - 1) / decLen P.bit)
          (by rw [hsl]; omega) (fun k hk => by
            have hk' : k < ((vals input).map (cdig P)).length := by rw [hdsl]; omega
            rw [list_getElem!_eq _ _ hk']; exact hall _ (List.getElem_mem hk'))
        have hlast : ((vals input).map (cdig P))[input.length - 1]! < 2 ^ P.bit := by
          have hk' : input.length - 1 < ((vals input).map (cdig P)).length := by rw [hdsl]; omega
          rw [list_getElem!_eq _ _ hk']; exact hall _ (List.getElem_mem hk')
        refine ⟨⟨_, _, hm⟩, (by rw [hpos, hsl]; omega), fun h => (by rw [hkind] at h; cases h), ?_,
          fun h => (by rw [hkind] at h; cases h), fun h => (by rw [hkind] at h; cases h),
          by rw [hread, hpos]; exact hK, ?_, ?_⟩
        · intro _
          refine ⟨?_, hctb⟩
          rw [hpos]
          apply F.symbol_of_good
          rw [← hgetD _ (by omega)]; exact hlast
        · rw [hread, hwrit]; exact hpl1
        · rw [htake, hread, hpl2]
    | false =>
      rw [hany] at hm
      simp only [Bool.false_eq_true, ite_false] at hm
      obtain ⟨n, hn, hnv, hout⟩ := b3 hfi hany
      have hxl := (bytesD_encode P.bit h1 h2 P.msb _ hall (by rw [hdsl]; exact hval) hany (idA P.bit)).2.1
      rw [hdsl] at hxl
      refine ⟨?_, fun k q hkq => (by rw [hm] at hkq; cases hkq), ?_,
        fun p hp => (by rw [hn] at hp; cases hp)⟩
      · intro x hx
        rw [hm] at hx
        simp only [DecodeResult.ok.injEq] at hx
        subst hx
        exact ⟨n, hn, by rw [hnv, hxl], by rw [hnv, ho], hout⟩
      · intro n' hn'
        rw [hn] at hn'
        simp only [core.result.Result.Ok.injEq] at hn'
        subst hn'
        exact ⟨_, hm, by rw [hnv, hxl], hout⟩

/-! ## Instances for the standard constants -/

set_option maxRecDepth 100000 in
theorem ctb_plain_consts :
    (consts.map Prod.snd).all (fun P => !plainUnpadded P || P.ctbEff) = true := by
  decide +kernel

theorem plain_consts : ∀ p ∈ consts, plainUnpadded p.2 = true →
    ∃ e, p.1 = ok e ∧ Facts e p.2 ∧ p.2.ctbEff = true := by
  intro p hp hplain
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  refine ⟨e, he, facts_of_valid hv, ?_⟩
  have := ctb_plain_consts
  simp only [List.all_eq_true, List.mem_map] at this
  have h := this p.2 ⟨p, hp, rfl⟩
  rw [hplain] at h
  simpa using h

/-- C-DEC-MUT-OK on arbitrary input (adapted body), for the 12 constants without padding,
wrapping or ignored characters: when the model accepts `⟦input⟧` with result `x`, the decoder
returns `Ok n` with `n = |x| ≤ m` and the first `n` output bytes are `x`. -/
theorem decode_mut_ok_consts : ∀ p ∈ consts, plainUnpadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∀ x, p.2.decode (vals input) = .ok x →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length ∧ n.val ≤ m ∧
          (vals res.2).take n.val = x := by
  intro p hp hplain
  obtain ⟨e, he, F, hctb⟩ := plain_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho x hx => ?_⟩
  subst ho
  obtain ⟨res, hres, hs⟩ := decode_mut_plain_spec F hplain hctb input output hl hdl
  obtain ⟨n, hn, hnx, hno, hout⟩ := hs.1 x hx
  exact ⟨res, hres, n, hn, hnx, by omega, by rw [hout, hnx, List.take_length]⟩

/-- C-DEC-MUT-ERR, strong form (adapted body), for the 12 constants without padding,
wrapping or ignored characters: the error kind and position are the model's, and the kind
is never `Length`. -/
theorem decode_mut_err_consts : ∀ p ∈ consts, plainUnpadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∀ k q, p.2.decode (vals input) = .err k q →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ pe : DecodePartial, res.1 = core.result.Result.Err pe ∧
          pe.error.position.val = q ∧ kindOf pe.error.kind = k ∧ k ≠ .length := by
  intro p hp hplain
  obtain ⟨e, he, F, hctb⟩ := plain_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho k q hkq => ?_⟩
  subst ho
  obtain ⟨res, hres, hs⟩ := decode_mut_plain_spec F hplain hctb input output hl hdl
  exact ⟨res, hres, hs.2.1 k q hkq⟩

/-- C-DEC-ERR-POS (adapted body) for the 12 constants without padding, wrapping or ignored
characters: `Err` iff the model rejects, the position is a valid input position, and the
character there has the class the error kind names. -/
theorem decode_mut_err_pos_consts : ∀ p ∈ consts, plainUnpadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ((∃ pe : DecodePartial, res.1 = core.result.Result.Err pe) ↔
          ∃ k q, p.2.decode (vals input) = .err k q) ∧
        ∀ pe : DecodePartial, res.1 = core.result.Result.Err pe →
          pe.error.position.val < input.length ∧
          (pe.error.kind = .Symbol →
            ∀ v, p.2.classify ((vals input).getD pe.error.position.val 0) ≠ .symbol v) ∧
          (pe.error.kind = .Trailing →
            (∃ v, p.2.classify ((vals input).getD pe.error.position.val 0) = .symbol v) ∧
              p.2.ctbEff = true) ∧
          (pe.error.kind = .Padding →
            p.2.classify ((vals input).getD pe.error.position.val 0) = .padding) ∧
          (pe.error.kind = .Length → p.2.ignored ≠ []) := by
  intro p hp hplain
  obtain ⟨e, he, F, hctb⟩ := plain_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho => ?_⟩
  subst ho
  obtain ⟨res, hres, hs⟩ := decode_mut_plain_spec F hplain hctb input output hl hdl
  obtain ⟨_, herr, _, hpe⟩ := hs
  refine ⟨res, hres, ⟨fun ⟨pe, hpe'⟩ => (hpe pe hpe').1, fun ⟨k, q, hkq⟩ => ?_⟩, ?_⟩
  · obtain ⟨pe, hpe', _⟩ := herr k q hkq; exact ⟨pe, hpe'⟩
  · intro pe hpe'
    obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := hpe pe hpe'
    have hl' : (vals input).length = input.length := vals_length input
    exact ⟨by rw [← vals_length]; exact h1, h2, h3, h4, h5⟩

/-- C-DEC-PARTIAL (adapted body) for the 12 constants without padding, wrapping or ignored
characters. -/
theorem decode_mut_partial_consts : ∀ p ∈ consts, plainUnpadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∀ pe : DecodePartial, res.1 = core.result.Result.Err pe →
          pe.read.val ≤ pe.error.position.val ∧
          (∃ m', p.2.decodeLen pe.read.val = .ok m' ∧ pe.written.val ≤ m') ∧
          p.2.decodeOpt ((vals input).take pe.read.val) = some ((vals res.2).take pe.written.val) := by
  intro p hp hplain
  obtain ⟨e, he, F, hctb⟩ := plain_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho => ?_⟩
  subst ho
  obtain ⟨res, hres, hs⟩ := decode_mut_plain_spec F hplain hctb input output hl hdl
  refine ⟨res, hres, fun pe hpe => ?_⟩
  obtain ⟨_, _, _, _, _, _, h6, h7, h8⟩ := hs.2.2.2 pe hpe
  exact ⟨h6, h7, h8⟩

/-! ## Canonicity -/

/-- M-DEC-CANON, for parameters whose alphabet has at most `2^bit` symbols (all 18 standard
constants have exactly `2^bit`). -/
theorem m_dec_canon (P : Params) (hb1 : 1 ≤ P.bit) (hb2 : P.bit ≤ 6)
    (hsym : P.symbols.length ≤ 2 ^ P.bit) (hc : P.canonical = true) (s x : List Nat)
    (h : P.decode s = .ok x) : P.encode x = s := by
  simp only [Params.canonical, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨hctb, hpad⟩, hign⟩, hwr⟩, htf⟩ := hc
  have htr : ∀ c, P.translate c = c := by
    intro c; unfold Params.translate; rw [htf]; rfl
  have hmap : s.map P.translate = s := by
    conv_rhs => rw [← List.map_id s]
    exact List.map_congr_left (fun c _ => htr c)
  unfold Params.decode DataEncodingSpec.decode at h
  rw [hmap, hctb, hpad] at h
  simp only at h
  split at h
  · rename_i hvalid
    rw [decodeRun_eq] at h
    cases hf : s.findIdx? (fun c => (indexOf? P.symbols c).isNone) with
    | some i => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      simp only [Bool.true_and] at h
      split at h
      · cases h
      · rename_i hany
        simp only [DecodeResult.ok.injEq] at h
        subst h
        have hsome : ∀ c ∈ s, ∃ v, indexOf? P.symbols c = some v := by
          intro c hc
          have := List.findIdx?_eq_none_iff.mp hf c hc
          cases h' : indexOf? P.symbols c with
          | none => rw [h'] at this; simp at this
          | some v => exact ⟨v, rfl⟩
        have hvs : ∀ v ∈ s.map (mdig P.symbols), v < 2 ^ P.bit := by
          intro v hv
          simp only [List.mem_map] at hv
          obtain ⟨c, hc, rfl⟩ := hv
          obtain ⟨w, hw⟩ := hsome c hc
          obtain ⟨hwl, _⟩ := indexOf_some hw
          simp only [mdig, hw, Option.getD_some]; omega
        have := bytesD_encode P.bit hb1 hb2 P.msb _ hvs (by simpa [validUnpadLen] using hvalid)
          (by simpa using hany) P.symbols
        unfold Params.encode
        rw [hwr, hpad]
        simp only
        rw [this.1, List.map_map]
        conv_rhs => rw [← List.map_id s]
        apply List.map_congr_left
        intro c hc
        obtain ⟨w, hw⟩ := hsome c hc
        simp only [Function.comp, mdig, hw, Option.getD_some, id]
        exact indexOf_getD hw
  · cases h

set_option maxRecDepth 100000 in
theorem symbols_len_consts :
    (consts.map Prod.snd).all (fun P => P.symbols.length == 2 ^ P.bit) = true := by
  decide +kernel

theorem canonical_plain (P : Params) (h : P.canonical = true) : plainUnpadded P = true := by
  simp only [Params.canonical, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, hpad⟩, hign⟩, hwr⟩, _⟩ := h
  simp [plainUnpadded, hpad, hign, hwr]

/-- C-DEC-CANON (adapted bodies) for the 6 canonical constants: when `decode_mut_adapted`
returns `Ok n`, the specification's encoding of the decoded prefix is `⟦input⟧`; and when the
input satisfies the `encode_mut` precondition (`|input| ≤ usize::MAX / 512`, which bounds the
decoded length), `encode_mut_adapted` of the decoded output reproduces `⟦input⟧`. -/
theorem decode_mut_canon_consts : ∀ p ∈ consts, p.2.canonical = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∀ n : Std.Usize, res.1 = core.result.Result.Ok n →
          n.val = res.2.length ∧
          p.2.encode ((vals res.2).take n.val) = vals input ∧
          (input.length ≤ Usize.max / 512 → ∀ out0 : Slice Std.U8,
            out0.length = p.2.encodedLen res.2.length →
            ∃ enc, adapted.Encoding.encode_mut_adapted e res.2 out0 = ok enc ∧
              vals enc = vals input) := by
  intro p hp hcan
  have hplain := canonical_plain p.2 hcan
  obtain ⟨e, he, F, hctb⟩ := plain_consts p hp hplain
  have hw : p.2.wrap = none := by
    simp only [plainUnpadded, Bool.and_eq_true, Option.isNone_iff_eq_none] at hplain; exact hplain.1.2
  obtain ⟨e', he', henc⟩ := encode_mut_consts p hp hw
  have hee : e' = e := by rw [he] at he'; simpa using he'.symm
  subst hee
  have hsym : p.2.symbols.length ≤ 2 ^ p.2.bit := by
    have := symbols_len_consts
    simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at this
    rw [this p.2 ⟨p, hp, rfl⟩]
  refine ⟨e', he, fun input output m hl hdl ho => ?_⟩
  subst ho
  obtain ⟨res, hres, hs⟩ := decode_mut_plain_spec F hplain hctb input output hl hdl
  refine ⟨res, hres, fun n hn => ?_⟩
  obtain ⟨x, hx, hnx, hout⟩ := hs.2.2.1 n hn
  have hlen : n.val = res.2.length := by rw [hnx, ← hout, vals_length]
  have htake : (vals res.2).take n.val = x := by rw [hout, hnx, List.take_length]
  have hcanon := m_dec_canon p.2 F.bit_lo F.bit_hi hsym hcan _ _ hx
  refine ⟨hlen, by rw [htake, hcanon], fun hl512 out0 hout0 => ?_⟩
  have hxl : res.2.length ≤ Usize.max / 512 := by
    obtain ⟨n', hn', _, hno, _⟩ := hs.1 x hx
    rw [hn] at hn'
    simp only [core.result.Result.Ok.injEq] at hn'
    subst hn'
    have hob := F.bit_hi
    rw [← hlen, hno, (plain_decodeLen _ hplain _ _ hdl).2]
    have := Nat.div_le_self (input.length * p.2.bit) 8
    have hd : input.length * p.2.bit / 8 ≤ input.length := by
      rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
      have : input.length * p.2.bit ≤ input.length * 6 := Nat.mul_le_mul_left _ hob
      omega
    omega
  obtain ⟨enc, hencEq, hencv⟩ := henc res.2 out0 hxl hout0
  refine ⟨enc, hencEq, ?_⟩
  rw [hencv, hout, hcanon]

end DataEncodingProofs
