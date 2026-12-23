/-
  Adapted profile: `Encoding::is_canonical` (C-CANONICAL-FLAG) and
  `Encoding::interpret_byte` (C-INTERPRET) through the S6 accessors.
-/
import Proofs.ApiConsts
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- Table condition checked by the release loop for one byte `i`. -/
def canonAt (b : Nat) (sym val : Nat → Nat) (i : Nat) : Prop :=
  val i = 128 ∨ (val i < 2 ^ b ∧ sym (val i) = i)

theorem canonical_loop (bit : Std.Usize) (sym val : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) :
    ∀ r : core.ops.range.Range Std.Usize, r.end.val = 256 → r.start.val ≤ 256 →
    (∀ i < r.start.val, canonAt bit.val (fun q => sym.val[q]!.val) (fun q => val.val[q]!.val) i) →
    adapted.canonical_tables_a_loop r bit sym val ⦃ res =>
      (res = true ↔ ∀ i < 256, canonAt bit.val (fun q => sym.val[q]!.val) (fun q => val.val[q]!.val) i) ⦄ := by
  intro r he hs hall
  unfold adapted.canonical_tables_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Std.Usize) => q.end.val - q.start.val)
    (inv := fun q => q.end.val = 256 ∧ q.start.val ≤ 256 ∧
      ∀ i < q.start.val, canonAt bit.val (fun q => sym.val[q]!.val) (fun q => val.val[q]!.val) i)
  · rintro r' ⟨he', hs', ha'⟩
    unfold adapted.canonical_tables_a_loop.body
    by_cases hlt : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho⟩
      simp only [hlt, ite_true] at ho
      obtain ⟨rfl, hr1⟩ := ho
      have hre : r1.end = r'.end := by assumption
      have hre' : r1.end.val = r'.end.val := by rw [hre]
      simp only
      have hvl : val.val.length = 256 := by simp
      have hsl : sym.val.length = 256 := by simp
      have hidx : r'.start.val < val.length := by simp [Std.Array.length]; omega
      step as ⟨v, hv⟩
      have hvv : v.val = val.val[r'.start.val]!.val := by
        rw [hv]; simp [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show r'.start.val < val.val.length by rw [hvl]; omega)]
      have hI : (INVALID : Std.U8).val = 128 := by unfold INVALID; rfl
      split
      · rename_i hinv
        simp only [WP.spec_ok]
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro i hi
        by_cases h : i < r'.start.val
        · exact ha' i h
        · have : i = r'.start.val := by omega
          subst this; left; show val.val[r'.start.val]!.val = 128; rw [← hvv, hinv, hI]
      · rename_i hinv
        have hne : v.val ≠ 128 := fun h => hinv (UScalar.eq_of_val_eq (by rw [h, hI]))
        have hb8 : bit.val < 8 := by omega
        step as ⟨p2, hp2, _⟩
        have hp2v : p2.val = 2 ^ bit.val := by
          rw [hp2]; simp [Nat.shiftLeft_eq]
          have : 2 ^ bit.val ≤ 64 := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) hb2; simpa using this
          have hU : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; simp
          rw [hU]; exact Nat.mod_eq_of_lt (by omega)
        split
        · rename_i hge
          have hpv : p2.val ≤ v.val := by scalar_tac
          have hge' : 2 ^ bit.val ≤ v.val := by omega
          simp only [WP.spec_ok]
          constructor
          · intro h; cases h
          · intro h
            rcases h r'.start.val (by omega) with h1 | ⟨h1, _⟩
            · simp only at h1; exact absurd (by rw [hvv]; exact h1) hne
            · simp only at h1; rw [← hvv] at h1; omega
        · rename_i hlt2
          have hlt2' : v.val < 2 ^ bit.val := by
            have hnp : ¬ (p2.val ≤ v.val) := fun h => hlt2 (by scalar_tac)
            omega
          have h64 : 2 ^ bit.val ≤ 64 := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) hb2; simpa using this
          step as ⟨i3, hi3⟩
          have hi3v : i3.val = v.val := by
            rw [hi3]; simp [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_numBits (by omega))
          have hidx2 : i3.val < sym.length := by simp [Std.Array.length]; omega
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          have hi4v : i4.val = sym.val[v.val]!.val := by
            rw [hi4]; simp [hi3v, List.getElem!_eq_getElem?_getD,
              List.getElem?_eq_getElem (show v.val < sym.val.length by rw [hsl]; omega)]
          have hi5v : i5.val = i4.val := by
            rw [hi5]; simp [UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (lt_numBits (by have := i4.hBounds; simp at this; omega))
          split
          · rename_i hne2
            have hne2' : i5.val ≠ r'.start.val := by
              intro h; have : i5 = r'.start := UScalar.eq_of_val_eq h
              simp [this] at hne2
            simp only [WP.spec_ok]
            constructor
            · intro h; cases h
            · intro h
              rcases h r'.start.val (by omega) with h1 | ⟨_, h2⟩
              · simp only at h1; exact absurd (by rw [hvv]; exact h1) hne
              · simp only at h2; exfalso; apply hne2'; rw [hi5v, hi4v, hvv]; exact h2
          · rename_i heq2
            have heq2' : i5.val = r'.start.val := by
              simp [bne_iff_ne] at heq2; rw [heq2]
            simp only [WP.spec_ok]
            refine ⟨by omega, by omega, ?_, by omega⟩
            intro i hi
            by_cases h : i < r'.start.val
            · exact ha' i h
            · have : i = r'.start.val := by omega
              subst this; right
              refine ⟨by show val.val[r'.start.val]!.val < _; rw [← hvv]; exact hlt2', ?_⟩
              show sym.val[val.val[r'.start.val]!.val]!.val = r'.start.val
              rw [← hvv, ← hi4v, ← hi5v, heq2']
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho⟩
      simp only [hlt, ite_false] at ho
      obtain ⟨rfl, hr1⟩ := ho
      simp only [WP.spec_ok, true_iff]
      intro i hi; exact ha' i (by omega)
  · exact ⟨he, hs, hall⟩

/-- Boolean form of the canonicity table check, over the documented parameters. -/
def canonBool (P : Params) : Bool :=
  P.ctbEff && (List.range 256).all (fun i =>
    let v := classByte (P.classify i)
    v == 128 || (decide (v < 2 ^ P.bit) && P.symbols.getD (v % 2 ^ P.bit) 0 == i))

theorem is_canonical_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    adapted.Encoding.is_canonical_adapted e ⦃ r => r = canonBool P ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  unfold adapted.Encoding.is_canonical_adapted
  apply WP.spec_bind F.ctb_spec; intro c hc
  cases c with
  | false => simp only [Bool.false_eq_true, ite_false, WP.spec_ok, canonBool, ← hc, Bool.false_and]
  | true =>
    simp only [ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind F.sym_a_spec; intro a ha
    apply WP.spec_bind F.val_a_spec; intro a1 ha1
    unfold adapted.canonical_tables_a
    apply WP.spec_mono (canonical_loop b a a1 (by omega) (by omega) _ rfl (by simp) (by simp))
    intro r hr
    have hct : P.ctbEff = true := hc.symm
    rw [Bool.eq_iff_iff, hr]
    simp only [canonBool, hct, Bool.true_and, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    apply forall_congr'; intro i; apply imp_congr_right; intro hi
    unfold canonAt
    simp only [ha1 i hi, hb]
    constructor
    · rintro (h | ⟨h1', h2'⟩)
      · left; exact h
      · right; refine ⟨h1', ?_⟩
        have hq : classByte (P.classify i) < 256 := by
          have : 2 ^ P.bit ≤ 64 := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) h2; simpa using this
          omega
        rw [ha _ hq] at h2'; exact h2'
    · rintro (h | ⟨h1', h2'⟩)
      · left; exact h
      · right; refine ⟨h1', ?_⟩
        have hq : classByte (P.classify i) < 256 := by
          have : 2 ^ P.bit ≤ 64 := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) h2; simpa using this
          omega
        rw [ha _ hq]; exact h2'

set_option maxRecDepth 100000 in
/-- For every standard constant, the table check agrees with the documented canonicity. -/
theorem canonBool_consts : (consts.map Prod.snd).all (fun P => canonBool P == P.canonical) = true := by
  decide +kernel

/-- C-CANONICAL-FLAG on the adapted body, for every standard constant. -/
theorem is_canonical_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧
    ∃ r, adapted.Encoding.is_canonical_adapted e = ok r ∧ r = p.2.canonical := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  obtain ⟨r, hr, hrv⟩ := spec_result_ok (is_canonical_generic (facts_of_valid hv))
  refine ⟨e, he, r, hr, ?_⟩
  have := canonBool_consts
  simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at this
  rw [hrv]; exact this p.2 ⟨p, hp, rfl⟩

/-- Relation between a release `Character` and a model character class. -/
def charRel : Character → CharClass → Prop
  | Character.Symbol v, .symbol w => v.val = w
  | Character.Padding, .padding => True
  | Character.Ignored, .ignored => True
  | Character.Invalid, .invalid => True
  | _, _ => False

theorem interpret_byte_adapted_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) (c : Std.U8) :
    adapted.Encoding.interpret_byte_adapted e c ⦃ ch => charRel ch (P.classify c.val) ⦄ := by
  unfold adapted.Encoding.interpret_byte_adapted
  apply WP.spec_bind F.val_a_spec; intro a ha
  have hcv : c.val < 256 := c.hBounds
  have hv := ha c.val hcv
  have hsl := F.symlt c.val hcv
  have h6 := F.bit_hi
  have h64 : 2 ^ P.bit ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h6; simpa using this
  have hcast : (UScalar.cast UScalarTy.Usize c).val = c.val := by
    simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by omega : c.val < 2 ^ 32))]
  have hidx : (UScalar.cast UScalarTy.Usize c).val < a.length := by
    rw [hcast]; simp [Std.Array.length]; omega
  obtain ⟨x, hx, hxv⟩ := spec_result_ok (Array.index_usize_spec a _ hidx)
  simp only [lift, bind_ok, hx]
  have hi1 : x.val = classByte (P.classify c.val) := by
    have hcl : c.val < a.val.length := by simp [Std.Array.length] at hidx ⊢; omega
    rw [← hv]; subst hxv; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hcl]
  split
  · simp only [WP.spec_ok]
    have hl : (UScalar.mk (128#8) : Std.U8).val = 128 := rfl
    simp only [hl] at hi1
    revert hi1 hsl
    cases P.classify c.val <;> simp [classByte, charRel] <;> omega
  · simp only [WP.spec_ok]
    have hl : (UScalar.mk (129#8) : Std.U8).val = 129 := rfl
    simp only [hl] at hi1
    revert hi1 hsl
    cases P.classify c.val <;> simp [classByte, charRel] <;> omega
  · simp only [WP.spec_ok]
    have hl : (UScalar.mk (130#8) : Std.U8).val = 130 := rfl
    simp only [hl] at hi1
    revert hi1 hsl
    cases P.classify c.val <;> simp [classByte, charRel] <;> omega
  · rename_i h1 h2 h3
    have n1 : x.val ≠ 128 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n2 : x.val ≠ 129 := fun h => h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n3 : x.val ≠ 130 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp only [WP.spec_ok]
    have hxc : (UScalar.cast UScalarTy.Usize x).val = x.val := by
      simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by have := x.hBounds; simp at this; omega : x.val < 2 ^ 32))]
    rw [hi1] at n1 n2 n3 hxc
    revert n1 n2 n3 hsl hxc
    cases P.classify c.val <;> simp [classByte, charRel]

/-- C-INTERPRET on the adapted body (S6 accessor), for every standard constant and byte. -/
theorem interpret_byte_adapted_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧ ∀ c : Std.U8,
    ∃ ch, adapted.Encoding.interpret_byte_adapted e c = ok ch ∧ charRel ch (p.2.classify c.val) := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, fun c => spec_result_ok (interpret_byte_adapted_generic (facts_of_valid hv) c)⟩

end DataEncodingProofs
