import Proofs.TimestampStrict

/-! Timestamp contracts derived from the behaviour records T4:
T2 (rejection of out-of-range fields) and checked refutations of T3
(the documented contract) on concrete inputs. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

/-- T2 (weak): with the separators in place and the 14 digit positions ASCII digits,
fields outside `FieldsOK` give `Err(OutOfRange)`. -/
theorem weak_out_of_range (s : Slice U8) (h19 : 19 ≤ s.length) (hs : SepOK (bytes s))
    (hd : DigitsOK (bytes s))
    (hf : ¬ (let (y, mo, d, h, mi, se) := fieldsOf (bytes s); FieldsOK y mo d h mi se)) :
    date.parse_rfc3339_weak_adapted s ⦃ r => r = .Err .OutOfRange ⦄ := by
  apply spec_mono (parse_weak_obs s)
  intro r hr
  rw [weak_fields _ (by simpa using h19) hs hd] at hr
  simp only [fieldsOf] at hf hr
  simp only [hf, ite_false] at hr
  cases r with
  | Ok d => simp [resTs] at hr
  | Err e => cases e <;> simp_all [resTs, errOf]

/-- T2 (strict): the same for `parse_rfc3339` once its own format checks pass. -/
theorem strict_out_of_range (s : Slice U8) (h20 : 20 ≤ s.length) (h10 : at_ (bytes s) 10 = 84)
    (hend : at_ (bytes s) ((bytes s).length - 1) = 90 ∨ (bytes s).drop ((bytes s).length - 6) = bs "+00:00")
    (hs : SepOK (bytes s)) (hd : DigitsOK (bytes s))
    (hf : ¬ (let (y, mo, d, h, mi, se) := fieldsOf (bytes s); FieldsOK y mo d h mi se)) :
    date.parse_rfc3339_adapted s ⦃ r => r = .Err .OutOfRange ⦄ := by
  apply spec_mono (parse_strict_obs s)
  intro r hr
  have hL := bytes_length s
  have hm : parseStrictObs (bytes s) = parseWeakObs (bytes s) := by
    unfold parseStrictObs
    rw [if_neg (by intro h; rcases h with h | h | ⟨h1, h2⟩ <;> [omega; exact h h10; (rcases hend with h | h <;> [exact h1 h; exact h2 h])])]
  rw [hm, weak_fields _ (by omega) hs hd] at hr
  simp only [fieldsOf] at hf hr
  simp only [hf, ite_false] at hr
  cases r with
  | Ok d => simp [resTs] at hr
  | Err e => cases e <;> simp_all [resTs, errOf]

/-! ### Checked refutations of T3 on NOTES witnesses -/

/-- A byte slice holding the UTF-8 bytes of a string literal. -/
def sliceOf (str : String) (n : Nat) (hn : str.toUTF8.toList.length = n) (hb : n ≤ 1000) : Slice U8 :=
  Slice.from (str.toUTF8.toList.map (fun b => (⟨b.toBitVec⟩ : U8))) (by rw [List.length_map, hn]; scalar_tac)

theorem bytes_sliceOf (str : String) (n hn hb) : bytes (sliceOf str n hn hb) = bs str := by
  simp only [bytes, sliceOf, Slice.from_val, bs, List.map_map, Function.comp_def]; rfl

/-- H12: the strict parser accepts bytes after `Z`; the documented contract rejects them. -/
theorem refute_strict_trailing_z :
    let s := sliceOf "1970-01-01T00:00:00ZZZZZ" 24 (by decide +kernel) (by decide)
    date.parse_rfc3339_adapted s ⦃ r => resTs r = .ok (0, 0) ∧ parseStrictDoc (bytes s) = .err .invalidFormat ⦄ := by
  intro s
  apply spec_mono (parse_strict_obs s)
  intro r hr
  rw [bytes_sliceOf] at hr ⊢
  exact ⟨by rw [hr]; decide +kernel, by decide +kernel⟩

/-- H13: an empty fraction is accepted by the strict parser. -/
theorem refute_strict_empty_fraction :
    let s := sliceOf "1970-01-01T00:00:00.Z" 21 (by decide +kernel) (by decide)
    date.parse_rfc3339_adapted s ⦃ r => resTs r = .ok (0, 0) ∧ parseStrictDoc (bytes s) = .err .invalidFormat ⦄ := by
  intro s
  apply spec_mono (parse_strict_obs s)
  intro r hr
  rw [bytes_sliceOf] at hr ⊢
  exact ⟨by rw [hr]; decide +kernel, by decide +kernel⟩

/-- H11: after a fraction the strict parser accepts an arbitrary `+xxxx` before a final `Z`. -/
theorem refute_strict_bad_offset :
    let s := sliceOf "1970-01-01T00:00:00.1+0X00Z" 27 (by decide +kernel) (by decide)
    date.parse_rfc3339_adapted s ⦃ r => resTs r = .ok (0, 100000000) ∧ parseStrictDoc (bytes s) = .err .invalidFormat ⦄ := by
  intro s
  apply spec_mono (parse_strict_obs s)
  intro r hr
  rw [bytes_sliceOf] at hr ⊢
  exact ⟨by rw [hr]; decide +kernel, by decide +kernel⟩

/-- H14: lower-case `t`/`z` (allowed by RFC 3339) are rejected. -/
theorem refute_strict_lowercase :
    let s := sliceOf "1970-01-01t00:00:00z" 20 (by decide +kernel) (by decide)
    date.parse_rfc3339_adapted s ⦃ r => resTs r = .err .invalidFormat ∧ parseStrictDoc (bytes s) = .ok (0, 0) ⦄ := by
  intro s
  apply spec_mono (parse_strict_obs s)
  intro r hr
  rw [bytes_sliceOf] at hr ⊢
  exact ⟨by rw [hr]; decide +kernel, by decide +kernel⟩

/-- H15: the UTC offset `-00:00` is rejected. -/
theorem refute_strict_minus_zero :
    let s := sliceOf "1970-01-01T00:00:00-00:00" 25 (by decide +kernel) (by decide)
    date.parse_rfc3339_adapted s ⦃ r => resTs r = .err .invalidFormat ∧ parseStrictDoc (bytes s) = .ok (0, 0) ⦄ := by
  intro s
  apply spec_mono (parse_strict_obs s)
  intro r hr
  rw [bytes_sliceOf] at hr ⊢
  exact ⟨by rw [hr]; decide +kernel, by decide +kernel⟩

/-- H10: after a fraction the weak parser reads a non-UTC offset as UTC. -/
theorem refute_weak_offset_ignored :
    let s := sliceOf "1970-01-01 00:00:00.5+05:30" 27 (by decide +kernel) (by decide)
    date.parse_rfc3339_weak_adapted s ⦃ r => resTs r = .ok (0, 500000000) ∧ parseWeakDoc (bytes s) = .err .invalidFormat ⦄ := by
  intro s
  apply spec_mono (parse_weak_obs s)
  intro r hr
  rw [bytes_sliceOf] at hr ⊢
  exact ⟨by rw [hr]; decide +kernel, by decide +kernel⟩

/-- H12 (weak): bytes after `Z` are ignored. -/
theorem refute_weak_trailing_z :
    let s := sliceOf "1970-01-01 00:00:00Zjunk" 24 (by decide +kernel) (by decide)
    date.parse_rfc3339_weak_adapted s ⦃ r => resTs r = .ok (0, 0) ∧ parseWeakDoc (bytes s) = .err .invalidFormat ⦄ := by
  intro s
  apply spec_mono (parse_weak_obs s)
  intro r hr
  rw [bytes_sliceOf] at hr ⊢
  exact ⟨by rw [hr]; decide +kernel, by decide +kernel⟩

end HumantimeProofs
