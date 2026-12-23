/-
  Adapted profile: `decode_mut_adapted` on arbitrary input for BASE64_MIME and
  BASE64_MIME_PERMISSIVE: C-DEC-MUT-IGNORE (both directions), C-DEC-ERR-POS (weak form) and
  C-DEC-PARTIAL, relative to `die_PadArb` (arbitrary-input property of `decode_pad_mut_a`).
-/
import Proofs.DecodeIgnoreErrLoop
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- The decode contracts for one run of `decode_mut` on `s` (C-DEC-MUT-IGNORE, C-DEC-ERR-POS
weak form, C-DEC-PARTIAL). -/
def die_Contract (P : Params) (s : List Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  (∀ x, P.decodeOpt s = some x → ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧
    n.val = x.length ∧ (vals res.2).take n.val = x) ∧
  (∀ n : Std.Usize, res.1 = core.result.Result.Ok n → ∃ x, P.decodeOpt s = some x ∧
    n.val = x.length ∧ (vals res.2).take n.val = x) ∧
  (∀ pe : DecodePartial, res.1 = core.result.Result.Err pe →
    P.decodeOpt s = none ∧
    pe.error.position.val < s.length ∧
    (pe.error.kind = .Symbol → ∀ v, P.classify (s.getD pe.error.position.val 0) ≠ .symbol v) ∧
    (pe.error.kind = .Trailing →
      (∃ v, P.classify (s.getD pe.error.position.val 0) = .symbol v) ∧ P.ctbEff = true) ∧
    (pe.error.kind = .Padding → P.classify (s.getD pe.error.position.val 0) = .padding) ∧
    (pe.error.kind = .Length → P.ignored ≠ []) ∧
    pe.read.val ≤ pe.error.position.val ∧
    (∃ m', P.decodeLen pe.read.val = .ok m' ∧ pe.written.val ≤ m') ∧
    P.decodeOpt (s.take pe.read.val) = some ((vals res.2).take pe.written.val))

theorem die_decodeOpt_eq (P : Params) (htr : P.translateFrom = []) (s : List Nat) :
    P.decodeOpt s = die_D P (die_strip (fun c => P.ignored.contains c) s) := by
  have hmap : s.map P.translate = s := by
    conv_rhs => rw [← List.map_id s]
    apply List.map_congr_left; intro c _
    simp [Params.translate, htr, indexOf?]
  unfold Params.decodeOpt die_D die_strip
  rw [hmap]
  cases DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff
    (s.filter fun c => !P.ignored.contains c) <;> rfl

theorem die_contract_of_post (P : Params) (htr : P.translateFrom = []) (p : Nat)
    (hp : P.pad = some p) (hig : P.ignored ≠ []) (s : List Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8)
    (h : die_Post P (fun c => P.ignored.contains c) s res) : die_Contract P s res := by
  obtain ⟨hok, herr⟩ := h
  have hdl : ∀ L, P.decodeLen L = .ok (L / decLen P.bit * encLen P.bit) := by
    intro L
    have : ¬ P.ignored.isEmpty = true := by simpa using hig
    simp [Params.decodeLen, hp, this]
  refine ⟨fun x hx => ?_, fun n hn => ?_, fun pe hpe => ?_⟩
  · rw [die_decodeOpt_eq P htr] at hx
    cases hr : res.1 with
    | Ok n =>
      obtain ⟨x', hx', hn, hpre⟩ := hok n hr
      rw [hx] at hx'; cases hx'
      exact ⟨n, rfl, hn, by rw [hn]; exact hpre⟩
    | Err pe =>
      have := (herr pe hr).1
      rw [hx] at this; cases this
  · obtain ⟨x, hx, hnx, hpre⟩ := hok n hn
    exact ⟨x, by rw [die_decodeOpt_eq P htr]; exact hx, hnx, by rw [hnx]; exact hpre⟩
  · obtain ⟨h1, h2, ⟨c1, c2, c3⟩, h4, h5, h6⟩ := herr pe hpe
    refine ⟨by rw [die_decodeOpt_eq P htr]; exact h1, h2, c1, c2, c3, fun _ => hig, h4,
      ⟨_, hdl _, h5⟩, by rw [die_decodeOpt_eq P htr]; exact h6⟩

theorem die_decode_mut_generic {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (p : Nat) (hp : P.pad = some p) (htr : P.translateFrom = []) (hig : P.ignored ≠ [])
    (hcl : ∀ c < 256, (classByte (P.classify c) = 129 ↔ P.ignored.contains c = true))
    (hsi : ∀ c, (c ∈ P.symbols ∨ c = p) → P.ignored.contains c = false)
    (hArb : die_PadArb P) (input output : Slice Std.U8)
    (hl : input.length ≤ Usize.max / 8)
    (hdlo : P.decodeLen input.length = .ok output.length) :
    adapted.Encoding.decode_mut_adapted e input output ⦃ res =>
      die_Contract P (vals input) res ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hig' : ¬ P.ignored.isEmpty = true := by simpa using hig
  have ho : output.length = input.length / decLen P.bit * encLen P.bit := by
    simp [Params.decodeLen, hp, hig'] at hdlo; omega
  have htt : tableTail P ≠ [] := by
    intro h
    unfold tableTail at h
    split at h
    · cases h
    · rename_i hw
      simp only [hig', ite_false] at h
      cases h
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv]; exact hl)); intro r hr
  unfold Params.decodeLen at hr
  simp only [hp, hig', Bool.false_eq_true, not_false_eq_true, or_true, ite_true, hilv] at hr
  cases r with
  | Err _ => simp [lenRel] at hr
  | Ok n =>
    simp only [lenRel] at hr
    have hn : n = Slice.len output := by
      apply UScalar.eq_of_val_eq; rw [hr]; simp [Slice.len, Slice.length] at ho ⊢; rw [ho]
    simp only [adapted.ok_eq_a, hn, decide_true, bind_ok, massert, ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    have hos : core.option.Option.is_some o = true := by
      rw [hp] at ho'; cases o <;> simp_all
    apply WP.spec_bind F.has_ignore_spec; intro hi hhi
    have hit : hi = true := by rw [hhi]; simpa using htt
    apply WP.spec_bind F.ctb_spec; intro c hc
    apply WP.spec_bind F.val_a_spec; intro vt hvt
    rw [hos, hit, hm, hc]
    have hvtb : ∀ c < 256, (vt.val[c]!).val = classByte (P.classify c) := hvt
    have hwi : ∀ c < 256, (wiIgn vt c ↔ (fun c => P.ignored.contains c) c = true) := by
      intro c hc'; unfold wiIgn; rw [hvtb c hc']; exact hcl c hc'
    apply WP.spec_mono (die_decode_wrap_mut_a_spec P p hp hArb b hb h1 h2 vt hvtb
      (fun c => P.ignored.contains c) hwi hsi input output ho hl)
    intro res hres
    exact die_contract_of_post P htr p hp hig _ res hres

set_option maxRecDepth 10000 in
theorem die_mime_side :
    ((List.range 256).all fun c =>
      (classByte (DataEncodingSpec.BASE64_MIME.classify c) == 129) ==
        DataEncodingSpec.BASE64_MIME.ignored.contains c) &&
    ((List.range 256).all fun c =>
      (classByte (DataEncodingSpec.BASE64_MIME_PERMISSIVE.classify c) == 129) ==
        DataEncodingSpec.BASE64_MIME_PERMISSIVE.ignored.contains c) &&
    ((symBase64 ++ [eq]).all fun c => !DataEncodingSpec.BASE64_MIME.ignored.contains c) = true := by
  decide +kernel

theorem die_mime_conds (P : Params)
    (hP : P = DataEncodingSpec.BASE64_MIME ∨ P = DataEncodingSpec.BASE64_MIME_PERMISSIVE) :
    P.pad = some eq ∧ P.translateFrom = [] ∧ P.ignored ≠ [] ∧
    (∀ c < 256, (classByte (P.classify c) = 129 ↔ P.ignored.contains c = true)) ∧
    (∀ c, (c ∈ P.symbols ∨ c = eq) → P.ignored.contains c = false) := by
  have hs := die_mime_side
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true'] at hs
  obtain ⟨⟨hA, hB⟩, hC⟩ := hs
  have hign : P.ignored = DataEncodingSpec.BASE64_MIME.ignored := by rcases hP with rfl | rfl <;> rfl
  have hsy : P.symbols = symBase64 := by rcases hP with rfl | rfl <;> rfl
  refine ⟨by rcases hP with rfl | rfl <;> rfl, by rcases hP with rfl | rfl <;> rfl,
    by rw [hign]; decide, ?_, ?_⟩
  · intro c hc
    rcases hP with rfl | rfl
    · have := hA c hc; constructor <;> intro h <;> simp_all
    · have := hB c hc; constructor <;> intro h <;> simp_all
  · intro c hc
    rw [hign]
    apply hC c
    rcases hc with h | h
    · rw [hsy] at h; exact List.mem_append_left _ h
    · subst h; simp

/-- C-DEC-MUT-IGNORE, C-DEC-ERR-POS (weak form) and C-DEC-PARTIAL for `BASE64_MIME` on arbitrary
input, relative to `die_PadArb` for its parameters. -/
theorem decode_mut_contract_BASE64_MIME_of_arb (hArb : die_PadArb DataEncodingSpec.BASE64_MIME) :
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 8 →
    DataEncodingSpec.BASE64_MIME.decodeLen input.length = .ok output.length →
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_IMPL input output = ok res ∧
      die_Contract DataEncodingSpec.BASE64_MIME (vals input) res := by
  intro input output hl hdl
  obtain ⟨hp, htr, hig, hcl, hsi⟩ := die_mime_conds _ (Or.inl rfl)
  exact spec_result_ok (die_decode_mut_generic (facts_of_valid valid_BASE64_MIME.2) eq hp htr hig
    hcl hsi hArb input output hl hdl)

/-- As `decode_mut_contract_BASE64_MIME_of_arb`, for `BASE64_MIME_PERMISSIVE`. -/
theorem decode_mut_contract_BASE64_MIME_PERMISSIVE_of_arb
    (hArb : die_PadArb DataEncodingSpec.BASE64_MIME_PERMISSIVE) :
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 8 →
    DataEncodingSpec.BASE64_MIME_PERMISSIVE.decodeLen input.length = .ok output.length →
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL input output =
        ok res ∧
      die_Contract DataEncodingSpec.BASE64_MIME_PERMISSIVE (vals input) res := by
  intro input output hl hdl
  obtain ⟨hp, htr, hig, hcl, hsi⟩ := die_mime_conds _ (Or.inr rfl)
  exact spec_result_ok (die_decode_mut_generic (facts_of_valid valid_BASE64_MIME_PERMISSIVE.2) eq hp
    htr hig hcl hsi hArb input output hl hdl)

end DataEncodingProofs
