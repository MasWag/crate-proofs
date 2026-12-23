import Proofs.TimestampHelpers

open Aeneas Aeneas.Std Aeneas.Std.WP

set_option maxHeartbeats 2000000

namespace HumantimeProofs
open humantime HumantimeSpec

/-- `date::Error` as the model's `TErr`. -/
def errOf : date.Error → TErr
  | .OutOfRange => .outOfRange
  | .InvalidDigit => .invalidDigit
  | .InvalidFormat => .invalidFormat

/-- Apply `f` to a successful model outcome. -/
def resMapOk {ε α β : Type} (f : α → β) : Res ε α → Res ε β
  | .ok a => .ok (f a)
  | .err e => .err e

/-- A Rust `Result<u32, Error>` as a model outcome. -/
def resU32 : core.result.Result U32 date.Error → Res TErr Nat
  | .Ok v => .ok v.val
  | .Err e => .err (errOf e)

/-- What the fraction loop adds for the digits `ds`, starting at place value `m`. -/
def placeSum : Nat → List Nat → Nat
  | _, [] => 0
  | m, d :: t => m * d + placeSum (m / 10) t

theorem drop_cons_at (b : Slice U8) (i : Nat) (hi : i < b.length) :
    (bytes b).drop i = (b.val[i]'(by simpa [Slice.length] using hi)).val :: (bytes b).drop (i + 1) := by
  have hi' : i < (bytes b).length := by simpa using hi
  rw [List.drop_eq_getElem_cons hi']
  simp [bytes]

theorem fraction_loop_spec (b : Slice U8) (nanos mult : U32) (idx : Usize)
    (h20 : 20 ≤ idx.val) (hle : idx.val ≤ b.length) (hb : nanos.val + 10 * mult.val ≤ 1000000000) :
    date.fraction_nanos_adapted_loop b nanos mult idx ⦃ r =>
      resU32 r = resMapOk (fun ds => nanos.val + placeSum mult.val ds)
        (fracScanObs b.length idx.val ((bytes b).drop idx.val)) ⦄ := by
  unfold date.fraction_nanos_adapted_loop
  apply loop.spec_decr_nat (fun st : U32 × U32 × Usize => b.length - st.2.2.val)
    (fun st => 20 ≤ st.2.2.val ∧ st.2.2.val ≤ b.length ∧ st.1.val + 10 * st.2.1.val ≤ 1000000000 ∧
      resMapOk (fun ds => st.1.val + placeSum st.2.1.val ds)
          (fracScanObs b.length st.2.2.val ((bytes b).drop st.2.2.val)) =
        resMapOk (fun ds => nanos.val + placeSum mult.val ds)
          (fracScanObs b.length idx.val ((bytes b).drop idx.val)))
  · rintro ⟨n, m, i⟩ ⟨hi20, hile, hnb, htgt⟩
    simp only [date.fraction_nanos_adapted_loop.body]
    split
    · rename_i hge
      apply (spec_ok _).mpr
      have hi : i.val = b.length := by scalar_tac
      rw [← htgt, hi]
      have : (bytes b).drop b.length = [] := by simp
      simp [this, fracScanObs, resMapOk, resU32, placeSum]
    · rename_i hlt
      have hi : i.val < b.length := by scalar_tac
      apply spec_bind (Slice.index_usize_spec b i hi); intro x hx
      rw [drop_cons_at b i.val hi, ← hx] at htgt
      split
      · rename_i hz
        have hx90 : x.val = 90 := by rw [hz]; rfl
        step*
        all_goals (rw [← htgt]; simp only [fracScanObs, hx90, ite_true]; split_ifs <;>
          simp_all [resMapOk, resU32, placeSum, errOf] <;> scalar_tac)
      · rename_i hz
        split
        · rename_i hp
          have hx43 : x.val = 43 := by rw [hp]; rfl
          have hx90 : x.val ≠ 90 := by intro h; apply hz; scalar_tac
          step*
          all_goals (rw [← htgt]; simp only [fracScanObs, hx43, hx90, ite_false, ite_true]; split_ifs <;>
            simp_all [resMapOk, resU32, placeSum, errOf] <;> scalar_tac)
        · rename_i hp
          apply spec_bind (to_digit_spec x); intro o ho
          cases o with
          | none =>
            simp only [Option.map_none] at ho
            have hd : isDigitB x.val = false := by by_contra h; simp [h] at ho
            apply (spec_ok _).mpr
            rw [← htgt]
            have hz' : x.val ≠ 90 := fun h => hz (by scalar_tac)
            have hp' : x.val ≠ 43 := fun h => hp (by scalar_tac)
            simp [fracScanObs, hz', hp', hd, resMapOk, resU32, errOf]
          | some d =>
            simp only [Option.map_some] at ho
            have hd : isDigitB x.val := by by_contra h; simp [h] at ho
            simp only [hd, ite_true, Option.some.injEq] at ho
            have hd' := hd
            simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at hd'
            have hz' : x.val ≠ 90 := fun h => hz (by scalar_tac)
            have hp' : x.val ≠ 43 := fun h => hp (by scalar_tac)
            have hd9 : d.val ≤ 9 := by omega
            have hmd : m.val * d.val ≤ 9 * m.val := by
              calc m.val * d.val ≤ m.val * 9 := Nat.mul_le_mul_left _ hd9
                _ = 9 * m.val := by ring
            step*
            refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
            · have : mult1.val * 10 ≤ m.val := by rw [mult1_post]; omega
              scalar_tac
            · rw [← htgt, idx1_post]
              simp only [fracScanObs, hz', hp', hd, ite_false, ite_true]
              cases hrec : fracScanObs b.length (i.val + 1) ((bytes b).drop (i.val + 1)) with
              | ok ds => simp [resMapOk, placeSum, nanos1_post, i2_post, mult1_post, ho]; ring
              | err e => simp [resMapOk]
  · exact ⟨h20, hle, hb, rfl⟩


theorem foldl_dec_acc (a : Nat) (l : List Nat) :
    l.foldl (fun acc d => acc * 10 + d) a = a * 10 ^ l.length + l.foldl (fun acc d => acc * 10 + d) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 10 + x)]
    ring

theorem placeSum_zero (l : List Nat) : placeSum 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [placeSum, ih]

theorem foldl_replicate_zero (k : Nat) :
    (List.replicate k 0).foldl (fun acc d => acc * 10 + d) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem pad_placeSum (ds : List Nat) (k n : Nat) (hkn : k ≤ n) :
    ((ds ++ List.replicate n 0).take k).foldl (fun acc d => acc * 10 + d) 0 =
      placeSum (10 ^ k / 10) ds := by
  induction ds generalizing k n with
  | nil =>
    simp only [List.nil_append, List.take_replicate, placeSum]
    exact foldl_replicate_zero _
  | cons d t ih =>
    cases k with
    | zero => simp [placeSum, placeSum_zero]
    | succ j =>
      simp only [List.cons_append, List.take_succ_cons, List.foldl_cons]
      rw [foldl_dec_acc, ih j n (by omega)]
      have hl : ((t ++ List.replicate n 0).take j).length = j := by simp; omega
      rw [hl]
      simp only [placeSum, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 10)]
      ring

theorem nanosOfFrac_eq (ds : List Nat) : nanosOfFrac ds = placeSum 100000000 ds := by
  unfold nanosOfFrac
  rw [pad_placeSum ds 9 9 (le_refl _)]
  norm_num

theorem bs_utc : bs "+00:00" = [43, 48, 48, 58, 48, 48] := by decide +kernel

theorem suffix_nanos_spec (b : Slice U8) (h19 : 19 ≤ b.length) :
    date.suffix_nanos_adapted b ⦃ r => resU32 r = resMapOk nanosOfFrac (suffixObs (bytes b)) ⦄ := by
  have hbl := bytes_length b
  have h19' : 19 < b.length ∨ b.length = 19 := by omega
  unfold date.suffix_nanos_adapted
  simp only [Slice.len]
  split
  · rename_i hgt
    have hgt' : 19 < b.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec b 19#usize (by scalar_tac)); intro x hx
    have hat : at_ (bytes b) 19 = x.val := by rw [bytes_at b (by scalar_tac)]; simp [hx]
    split
    · rename_i hdot
      have hx46 : x.val = 46 := by rw [hdot]; rfl
      unfold date.fraction_nanos_adapted
      apply spec_mono (fraction_loop_spec b 0#u32 100000000#u32 20#usize (by simp) (by scalar_tac) (by simp))
      intro r hr
      rw [hr]
      simp only [suffixObs, hat, hx46, hgt', true_and, if_true, ite_true]
      split <;> simp_all [resMapOk, nanosOfFrac_eq, Slice.length]
    · rename_i hdot
      have hx46 : x.val ≠ 46 := fun h => hdot (by scalar_tac)
      have hn19 : b.length ≠ 19 := by omega
      simp only [suffixObs, hat, hx46, hgt', and_false, if_false, ite_false, hn19, bs_utc]
      split
      · split
        · rename_i h25
          apply (spec_ok _).mpr
          have : ¬ (b.val).length ≤ 25 := by scalar_tac
          have h19n : (b.val).length ≠ 19 := by scalar_tac
          simp [this, h19n, resMapOk, resU32, errOf]
        · rename_i h25
          have h25' : (b.val).length ≤ 25 := by scalar_tac
          split
          · rename_i hz
            have hx90 : x.val ≠ 90 := fun h => by
              have : x = 90#u8 := by scalar_tac
              simp [this] at hz
            apply spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ b (by scalar_tac))
            intro s hs
            simp only [lift, bind_ok, bind_tc_ok]
            apply spec_bind (bytes_eq_spec s _); intro e he
            have hsb : bytes s = (bytes b).drop 19 := by
              simp only [bytes, hs.1, List.map_drop]; rfl
            have hlit : bytes (Array.to_slice (Array.make 6#usize [43#u8, 48#u8, 48#u8, 58#u8, 48#u8, 48#u8])) =
                [43, 48, 48, 58, 48, 48] := by
              decide +kernel
            rw [hsb, hlit] at he
            subst he
            split <;> (apply (spec_ok _).mpr; simp_all [resMapOk, resU32, errOf, nanosOfFrac])
          · rename_i hz
            have hx90 : x.val = 90 := by simp at hz; scalar_tac
            apply (spec_ok _).mpr
            simp [hx90, h25', resMapOk, resU32, nanosOfFrac]
      · rename_i hne; exfalso; simp at hne; scalar_tac
  · rename_i hle
    have hl19 : b.length = 19 := by scalar_tac
    split
    · rename_i hne; exfalso; simp at hne; scalar_tac
    · apply (spec_ok _).mpr
      simp [suffixObs, hl19, resMapOk, resU32, nanosOfFrac]

end HumantimeProofs
