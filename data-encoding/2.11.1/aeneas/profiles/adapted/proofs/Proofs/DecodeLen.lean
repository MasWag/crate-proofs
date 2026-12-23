/-
  Adapted profile: `Encoding::decode_len` (C-DEC-LEN) for valid tables.
-/
import Proofs.EncodeApi
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

theorem gvu_char (b : Nat) : ∀ (l g : Nat), g ≤ l → validUnpadLen b g = true →
    (∀ m, g < m → m ≤ l → validUnpadLen b m = false) → greatestValidUnpad b l = g := by
  intro l
  induction l with
  | zero => intro g hg _ _; simp at hg; subst hg; rfl
  | succ l ih =>
    intro g hg hv hn
    by_cases h : g = l + 1
    · subst h; simp [greatestValidUnpad, hv]
    · have hf := hn (l + 1) (by omega) le_rfl
      simp only [greatestValidUnpad, hf]
      exact ih g (by omega) hv (fun m h1 h2 => hn m h1 (by omega))

theorem valid_mod (b x : Nat) (hb : b ≤ 6) : validUnpadLen b x = decide ((x % 8) * b % 8 < b) := by
  unfold validUnpadLen
  rw [Nat.mul_mod, Nat.mod_eq_of_lt (show b < 8 by omega)]

theorem unpad_ilen (b l : Nat) (h1 : 1 ≤ b) (h2 : b ≤ 6) :
    validUnpadLen b (l - (b * l % 8) / b) = true ∧
    ∀ m, l - (b * l % 8) / b < m → m ≤ l → validUnpadLen b m = false := by
  have hbl : b * l % 8 = b * (l % 8) % 8 := by rw [Nat.mul_mod, Nat.mod_eq_of_lt (show b < 8 by omega)]
  rw [hbl]
  have hr : l % 8 < 8 := Nat.mod_lt _ (by decide)
  have hq := Nat.div_add_mod l 8
  generalize hrr : l % 8 = r at *
  have hx : b * r % 8 / b ≤ r := Nat.div_le_of_le_mul (Nat.mod_le _ _)
  have hg : (l - b * r % 8 / b) % 8 = r - b * r % 8 / b := by
    generalize b * r % 8 / b = x at *
    rw [show l - x = (r - x) + 8 * (l / 8) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · rw [valid_mod _ _ h2, hg]
    interval_cases b <;> interval_cases r <;> decide
  · intro m hm1 hm2
    rw [valid_mod _ _ h2]
    have hm8 := Nat.div_add_mod m 8
    have hmr : m % 8 < 8 := Nat.mod_lt _ (by decide)
    have hmlo : r - b * r % 8 / b < m % 8 := by omega
    have hmhi : m % 8 ≤ r := by omega
    generalize m % 8 = t at *
    interval_cases b <;> interval_cases r <;> interval_cases t <;> first | rfl | omega

theorem decode_wrap_len_a_spec (bit : Std.Usize) (pad : Bool) (len : Std.Usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (hl : len.val ≤ Usize.max / 8) :
    adapted.decode_wrap_len_a bit pad len ⦃ p =>
      if pad then p.1.val = len.val / decLen bit.val * decLen bit.val ∧
          p.2.val = len.val / decLen bit.val * encLen bit.val
      else p.1.val = len.val - (bit.val * len.val % 8) / bit.val ∧ p.2.val = bit.val * len.val / 8 ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl : 1 ≤ decLen bit.val ∧ decLen bit.val ≤ 8 := by interval_cases bit.val <;> decide
  have hmx : 8 * len.val ≤ Usize.max := by
    have := Nat.div_mul_le_self Usize.max 8; omega
  unfold adapted.decode_wrap_len_a
  cases pad
  · simp only [Bool.false_eq_true, ite_false]
    have : bit.val * len.val ≤ Usize.max := by
      have := Nat.mul_le_mul_right len.val hb2; omega
    have : bit.val * len.val % 8 / bit.val ≤ len.val :=
      Nat.div_le_of_le_mul (Nat.mod_le _ _)
    step*
  · simp only [ite_true]
    unfold floor
    step as ⟨d, hd⟩
    step as ⟨q, hq⟩
    have hq1 : q.val * d.val ≤ len.val := by rw [hq]; exact Nat.div_mul_le_self _ _
    step as ⟨fl, hfl⟩
    step as ⟨q2, hq2⟩
    step as ⟨e, he⟩
    have : q2.val * e.val ≤ Usize.max := by
      rw [hq2, he, hd]
      have := Nat.div_mul_le_self len.val (decLen bit.val)
      have h3 : len.val / decLen bit.val * encLen bit.val ≤ len.val / decLen bit.val * 5 :=
        Nat.mul_le_mul_left _ hsz.2.2
      have h4 : len.val / decLen bit.val ≤ len.val := Nat.div_le_self _ _
      omega
    step as ⟨r, hr⟩
    simp [hfl, hq, hd, hr, hq2, he]

/-- Relation between the release `Result<usize, DecodeError>` and the model's `LenResult`. -/
def lenRel : core.result.Result Std.Usize DecodeError → LenResult → Prop
  | core.result.Result.Ok n, .ok k => n.val = k
  | core.result.Result.Err e, .lengthErr q => e.position.val = q ∧ e.kind = DecodeKind.Length
  | _, _ => False

theorem Facts.tail_ignored {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    (tableTail P != []) = !P.ignored.isEmpty := by
  have hw := F.wrap
  unfold tableTail Params.ignored
  cases hP : P.wrap with
  | none =>
    simp only [List.append_nil]
    split
    · rename_i h; simp [h]
    · rename_i h
      cases hi : P.ignore with
      | nil => exact absurd (by simp [hi]) h
      | cons x xs => rfl
  | some ws =>
    obtain ⟨w, sep⟩ := ws
    simp only [hP, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
    obtain ⟨⟨⟨⟨⟨_, _⟩, hs⟩, _⟩, _⟩, _⟩ := hw
    cases sep with
    | nil => simp at hs
    | cons y ys => cases P.ignore <;> rfl

/-- C-DEC-LEN (adapted body), generic over valid tables. -/
theorem decode_len_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) (len : Std.Usize)
    (hl : len.val ≤ Usize.max / 8) :
    adapted.Encoding.decode_len_adapted e len ⦃ r => lenRel r (P.decodeLen len.val) ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hti := F.tail_ignored
  unfold adapted.Encoding.decode_len_adapted adapted.Encoding.decode_len_dispatch_a
  step as ⟨m, hm⟩
  have : len ≤ m := by scalar_tac
  simp only [massert, this, ite_true, bind_ok]
  apply WP.spec_bind F.bit_spec; intro b hb
  apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
  apply WP.spec_bind F.pad_spec; intro o ho
  apply WP.spec_bind (decode_wrap_len_a_spec b (core.option.Option.is_some o) len (by omega) (by omega) hl)
  rintro ⟨i1, i2⟩ hi
  apply WP.spec_bind F.has_ignore_spec; intro hig hhig
  rw [hti] at hhig
  have hos : core.option.Option.is_some o = P.pad.isSome := by
    rw [← ho]; cases o <;> rfl
  rw [hos, hb] at hi
  unfold Params.decodeLen
  cases hpad : P.pad with
  | some p =>
    simp only [hpad, Option.isSome_some, ite_true] at hi
    obtain ⟨hi1, hi2⟩ := hi
    by_cases hig' : hig = true
    · simp only [hig', ite_true, WP.spec_ok]
      have : ¬ P.ignored.isEmpty := by rw [hig'] at hhig; simpa using hhig.symm
      simp [this, lenRel, hi2]
    · have hf : hig = false := by simpa using hig'
      have hie : P.ignored.isEmpty := by rw [hf] at hhig; simpa using hhig.symm
      simp only [hf, Bool.false_eq_true, ite_false]
      by_cases hle : len = i1
      · have hlv : len.val = i1.val := by rw [hle]
        simp only [hle, ite_true, WP.spec_ok]
        have : len.val % decLen P.bit = 0 := by
          rw [hlv, hi1]; exact Nat.mul_mod_left _ _
        rw [← hlv]; simp [this, lenRel, hi2]
      · simp only [hle, ite_false, WP.spec_ok]
        have hlv : len.val ≠ i1.val := fun h => hle (UScalar.eq_of_val_eq h)
        have : len.val % decLen P.bit ≠ 0 := by
          intro h0; apply hlv; rw [hi1]
          have := Nat.div_add_mod len.val (decLen P.bit); rw [Nat.mul_comm]; omega
        simp [this, hie, lenRel, hi1]
  | none =>
    simp only [hpad, Option.isSome_none, Bool.false_eq_true, ite_false] at hi
    obtain ⟨hi1, hi2⟩ := hi
    have hu := unpad_ilen P.bit len.val h1 h2
    have hcomm : len.val * P.bit = P.bit * len.val := Nat.mul_comm _ _
    by_cases hig' : hig = true
    · simp only [hig', ite_true, WP.spec_ok]
      have : ¬ P.ignored.isEmpty := by rw [hig'] at hhig; simpa using hhig.symm
      simp [this, lenRel, hi2, hcomm]
    · have hf : hig = false := by simpa using hig'
      have hie : P.ignored.isEmpty := by rw [hf] at hhig; simpa using hhig.symm
      simp only [hf, Bool.false_eq_true, ite_false]
      by_cases hle : len = i1
      · have hlv : len.val = i1.val := by rw [hle]
        simp only [hle, ite_true, WP.spec_ok]
        have hv : validUnpadLen P.bit len.val = true := by
          have := hu.1; rw [← hi1, ← hlv] at this; exact this
        rw [← hlv]; simp [hv, lenRel, hi2, hcomm]
      · simp only [hle, ite_false, WP.spec_ok]
        have hlv : len.val ≠ i1.val := fun h => hle (UScalar.eq_of_val_eq h)
        have hv : validUnpadLen P.bit len.val = false :=
          hu.2 len.val (by rw [hi1] at hlv; generalize P.bit * len.val % 8 / P.bit = x at hlv ⊢; omega) le_rfl
        have hg : greatestValidUnpad P.bit len.val = i1.val := by
          rw [hi1]; exact gvu_char P.bit len.val _ (Nat.sub_le _ _) hu.1 hu.2
        simp [hv, hie, lenRel, hg]

end DataEncodingProofs
