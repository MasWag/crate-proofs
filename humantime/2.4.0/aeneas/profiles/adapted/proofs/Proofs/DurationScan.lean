import Proofs.DurationDecode
import Proofs.DurationModel

/-! Duration parser, scanning layer: `parse_first_char_adapted`,
`scan_number_adapted` (with `parse_fractional_part_adapted`) and
`scan_unit_adapted` against the model's `skipWs`, `scanInt`, `scanFracObs` and
unit-word split, on decoded remainders (`At`). -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

/-- Error payloads as the specification's `DErr` (unit word as its bytes). -/
def absErr : duration.ErrorAdapted → DErr
  | .InvalidCharacter o => .invalidCharacter o.val
  | .NumberExpected o => .numberExpected o.val
  | .UnknownUnit st en v n => .unknownUnit st.val en.val (v.val.map (·.val)) n.val
  | .NumberOverflow => .numberOverflow
  | .Empty => .empty

/-- Remaining decoded length at a byte position (loop measure). -/
def rem (s : Slice U8) (p : Nat) : Nat := ((decodeAt ((bytes s).drop p) p).getD []).length

theorem rem_of_At {s : Slice U8} {p : Nat} {cs : Chars} (h : At s p cs) : rem s p = cs.length := by
  simp [rem, h.2]

theorem At_len_nil {s : Slice U8} {p : Nat} (h : At s p []) : p = s.length := by
  have := At_off h; simpa [offAt] using this.symm

theorem isDigitC_iff (c : Nat) : isDigitC c = true ↔ 48 ≤ c ∧ c ≤ 57 := by
  simp [isDigitC]

theorem u64max_eq : U64.max = U64MAX := by unfold U64MAX; scalar_tac

/-! ### `parse_first_char_adapted` -/

theorem first_char_spec (s : Slice U8) (pos : Usize) (cs : Chars) (h : At s pos.val cs) :
    duration.parse_first_char_adapted s pos ⦃ r =>
      match skipWs cs with
      | [] => ∃ p : Usize, r = .Ok (none, p) ∧ p.val = s.length
      | (c, _) :: rest =>
        if isDigitC c then ∃ (d : U64) (p : Usize), r = .Ok (some d, p) ∧ d.val = c - 48 ∧ At s p.val rest
        else r = .Err (.NumberExpected pos) ⦄ := by
  unfold duration.parse_first_char_adapted duration.parse_first_char_adapted_loop
  apply loop.spec_decr_nat (fun p : Usize => rem s p.val)
    (fun p => ∃ cs1, At s p.val cs1 ∧ skipWs cs1 = skipWs cs)
  · rintro p ⟨cs1, hA, hsk⟩
    simp only [duration.parse_first_char_adapted_loop.body]
    apply spec_bind (next_char_spec s p cs1 hA); intro o ho
    match cs1, hA, hsk, ho with
    | [], hA, hsk, ho =>
      subst ho
      rw [spec_ok]
      rw [← hsk]
      exact ⟨p, rfl, At_len_nil hA⟩
    | (c, oo) :: rest, hA, hsk, ho =>
      obtain ⟨c', p', rfl, hc, hlt, hA'⟩ := ho
      dsimp only
      simp only [uncurry_apply_pair, is_digit_eq, is_whitespace_eq, Std.bind_ok, hc]
      by_cases hdg : isDigitC c = true
      · have hge : 48 ≤ c'.val := hc ▸ ((isDigitC_iff _).mp hdg).1
        simp only [hdg, ↓reduceIte, Std.bind_ok]
        step*
        rw [← hsk, skipWs_cons_of_not_ws (isWS_of_digit hdg)]
        simp only [hdg, ite_true]
        refine ⟨_, _, rfl, ?_, hA'⟩
        scalar_tac
      · simp only [hdg, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        by_cases hw : isWS c = true
        · simp only [hw, ↓reduceIte, Std.bind_ok]
          rw [spec_ok]
          refine ⟨⟨rest, hA', ?_⟩, ?_⟩
          · rw [← hsk]; simp [skipWs, hw]
          · rw [rem_of_At hA', rem_of_At hA]; simp
        · simp only [hw, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
          rw [spec_ok]
          rw [← hsk, skipWs_cons_of_not_ws (by simpa using hw)]
          simp [hdg]
  · exact ⟨cs, h, rfl⟩

/-! ### `parse_fractional_part_adapted` -/

def FracOK (f : duration.FractionAdapted) (ds : List Nat) : Prop :=
  f.numerator.val = digval ds ∧ f.denominator.val = 10 ^ ds.length ∧ 1 ≤ ds.length ∧
    ds.length ≤ 19 ∧ ∀ d ∈ ds, d < 10

def RelFrac (s : Slice U8)
    (r : core.result.Result (duration.FractionAdapted × Usize × Usize) duration.ErrorAdapted) :
    Res DErr (List Nat × Chars) → Prop
  | .err e => ∃ e', r = .Err e' ∧ absErr e' = e
  | .ok (ds, r3) => ∃ f st p, r = .Ok (f, st, p) ∧ FracOK f ds ∧ st.val = offAt s.length r3 ∧
      At s st.val r3 ∧ At s p.val r3.tail

def FracInv (s : Slice U8) (T : Res DErr (List Nat × Chars))
    (st : Usize × Usize × U64 × U64 × Bool) : Prop :=
  ∃ cs1 acc, At s st.1.val cs1 ∧ scanFracObs RM s.length st.2.1.val acc cs1 = T ∧
    st.2.2.1.val = digval acc.reverse ∧ st.2.2.2.1.val = 10 ^ acc.length ∧
    (st.2.2.2.2 = true → st.2.2.1.val = 0) ∧ acc.length ≤ 19 ∧ (∀ d ∈ acc, d < 10) ∧
    (acc = [] ∨ st.2.1.val = offAt s.length cs1)

theorem den_one_iff (den : U64) (k : Nat) (h : den.val = 10 ^ k) : den = 1#u64 ↔ k = 0 := by
  constructor
  · intro he
    have : den.val = 1 := by rw [he]; rfl
    rw [h] at this
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact h0
    · have := Nat.one_lt_pow (n := k) (by omega) (by norm_num : 1 < 10); omega
  · intro hk; subst hk; apply UScalar.eq_imp; simp [h]

theorem fracOK_of (num den : U64) (acc : List Nat) (ha : acc ≠ []) (hnum : num.val = digval acc.reverse)
    (hden : den.val = 10 ^ acc.length) (hlen : acc.length ≤ 19) (hdig : ∀ d ∈ acc, d < 10) :
    FracOK { numerator := num, denominator := den } acc.reverse :=
  ⟨by simpa using hnum, by simpa using hden, by simp; exact List.length_pos_iff.mpr ha,
    by simpa using hlen, fun d hd => hdig d (by simpa using hd)⟩

theorem pow10_le (k : Nat) (h : k ≤ 19) : 10 ^ k ≤ 10 ^ 19 := Nat.pow_le_pow_right (by norm_num) h

theorem frac_spec (s : Slice U8) (pos off : Usize) (cs : Chars) (h : At s pos.val cs) :
    duration.parse_fractional_part_adapted s pos off ⦃ r =>
      RelFrac s r (scanFracObs RM s.length off.val [] cs) ⦄ := by
  unfold duration.parse_fractional_part_adapted duration.parse_fractional_part_adapted_loop
  apply loop.spec_decr_nat (fun st : Usize × Usize × U64 × U64 × Bool => rem s st.1.val)
    (FracInv s (scanFracObs RM s.length off.val [] cs))
  · rintro ⟨pos1, off1, num, den, zeros⟩ ⟨cs1, acc, hA, hT, hnum, hden, hz, hlen, hdig, hoff⟩
    simp only at hA hT hnum hden hz hoff
    simp only [uncurry_apply_pair, duration.parse_fractional_part_adapted_loop.body]
    apply spec_bind (next_char_spec s pos1 cs1 hA); intro o ho
    match cs1, hA, hT, hoff, ho with
    | [], hA, hT, hoff, ho =>
      subst ho
      dsimp only
      rw [scanFracObs] at hT
      by_cases ha : acc = []
      · subst ha
        have hd1 : den = 1#u64 := by simp at hden; scalar_tac
        simp only [hd1, ↓reduceIte]
        rw [spec_ok]; simp only at hT ⊢; rw [← hT]
        exact ⟨_, rfl, rfl⟩
      · have hd1 : ¬ den = 1#u64 := fun he =>
          ha (List.length_eq_zero_iff.mp ((den_one_iff den _ hden).mp he))
        simp only [hd1, ↓reduceIte]
        rw [spec_ok]; simp only [ha, ↓reduceIte] at hT; simp only; rw [← hT]
        have hoff1 : off1.val = offAt s.length [] := by
          rcases hoff with h0 | h0
          · exact absurd h0 ha
          · exact h0
        refine ⟨_, _, _, rfl, fracOK_of num den acc ha hnum hden hlen hdig, hoff1, ?_, hA⟩
        have : off1.val = pos1.val := by rw [hoff1, At_off hA]
        rw [this]; exact hA
    | (c, oo) :: rest, hA, hT, hoff, ho =>
      obtain ⟨c', p', rfl, hc, hlt, hA'⟩ := ho
      dsimp only
      simp only [uncurry_apply_pair]
      have hrem : rem s p'.val < rem s pos1.val := by rw [rem_of_At hA', rem_of_At hA]; simp
      have hoff' : offAt s.length rest = p'.val := At_off hA'
      have hk := digval_lt acc.reverse (fun d hd => hdig d (by simpa using hd))
      simp only [List.length_reverse] at hk
      by_cases hdg : isDigitC c = true
      · rw [frac_step_digit _ _ _ _ _ _ hdg] at hT
        have hcr := (isDigitC_iff c).mp hdg
        have hmul := U64.checked_mul_bv_spec den 10#u64
        have hov : (acc.length + 1 ≥ 20) ↔ U64.max < den.val * 10 := by
          have e : den.val * 10 = 10 ^ (acc.length + 1) := by rw [hden, pow_succ]
          rw [e, u64max_eq, ← pow10_succ_gt _ hlen]
        have hinvG : ∀ (m d : U64) (z : Bool), d.val = den.val * 10 →
            m.val = num.val * 10 + (c - 48) → (z = true → m.val = 0) → ¬ (acc.length + 1 ≥ 20) →
            FracInv s (scanFracObs RM s.length off.val [] cs) (p', p', m, d, z) := by
          intro m d z hdv hm' hzz hnov
          simp only [hnov, ↓reduceIte] at hT
          refine ⟨rest, (c - 48) :: acc, hA', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only; rw [← hoff']; exact hT
          · simp only [List.reverse_cons, digval_append_one]; rw [hm', hnum]
          · simp only [List.length_cons]; rw [pow_succ, ← hden]; exact hdv
          · exact hzz
          · simp only [List.length_cons]; omega
          · intro x hx; simp at hx; rcases hx with rfl | hx; · omega
            exact hdig x hx
          · exact Or.inr hoff'.symm
        have hovT : acc.length + 1 ≥ 20 → RelFrac s (core.result.Result.Err duration.ErrorAdapted.NumberOverflow)
            (scanFracObs RM s.length off.val [] cs) := by
          intro hge; simp only [hge, ↓reduceIte] at hT; rw [← hT]; exact ⟨_, rfl, rfl⟩
        have hnum18 : acc.length ≤ 18 → num.val * 10 + 9 ≤ U64.max := by
          intro h18
          have : 10 ^ acc.length ≤ 10 ^ 18 := Nat.pow_le_pow_right (by norm_num) h18
          rw [u64max_eq, hnum]; simp [U64MAX]; omega
        by_cases h48 : c = 48
        · subst h48
          have hc48 : c' = 48#u32 := by scalar_tac
          simp only [hc48, ↓reduceIte, lift, Std.bind_ok]
          cases hm : U64.checked_mul den 10#u64 with
          | none =>
            rw [hm] at hmul
            rw [spec_ok]; exact hovT (hov.mpr (by simpa using hmul))
          | some d =>
            rw [hm] at hmul; obtain ⟨hle, hdv, -⟩ := hmul
            have hnov : ¬ (acc.length + 1 ≥ 20) := fun h => absurd (hov.mp h) (by scalar_tac)
            cases zeros with
            | true =>
              try simp only [↓reduceIte]
              rw [spec_ok]
              exact ⟨hinvG num d true (by simpa using hdv) (by simp [hz rfl]) (fun _ => hz rfl) hnov, hrem⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmul2 := U64.checked_mul_bv_spec num 10#u64
              cases hm2 : U64.checked_mul num 10#u64 with
              | none =>
                rw [hm2] at hmul2
                exfalso; have := hnum18 (by omega); simp at hmul2; omega
              | some m =>
                rw [hm2] at hmul2; obtain ⟨-, hmv, -⟩ := hmul2
                simp only
                rw [spec_ok]
                exact ⟨hinvG m d false (by simpa using hdv) (by simpa using hmv) (by simp) hnov, hrem⟩
        · have hc48 : ¬ c' = 48#u32 := by scalar_tac
          have h49 : 49#u32 ≤ c' := by scalar_tac
          have h57 : c' ≤ 57#u32 := by scalar_tac
          simp only [hc48, h49, h57, ↓reduceIte, lift, Std.bind_ok]
          cases hm : U64.checked_mul den 10#u64 with
          | none =>
            rw [hm] at hmul
            rw [spec_ok]; exact hovT (hov.mpr (by simpa using hmul))
          | some d =>
            rw [hm] at hmul; obtain ⟨hle, hdv, -⟩ := hmul
            have hnov : ¬ (acc.length + 1 ≥ 20) := fun h => absurd (hov.mp h) (by scalar_tac)
            have hmul2 := U64.checked_mul_bv_spec num 10#u64
            have h9 := hnum18 (by omega)
            cases hm2 : U64.checked_mul num 10#u64 with
            | none =>
              rw [hm2] at hmul2
              exfalso; simp at hmul2; omega
            | some m =>
              rw [hm2] at hmul2; obtain ⟨-, hmv, -⟩ := hmul2
              simp only
              have hge : 48 ≤ c'.val := by omega
              step as ⟨i, hi⟩
              try simp only [lift, Std.bind_ok]
              have hadd := U64.checked_add_bv_spec m (UScalar.cast UScalarTy.U64 i)
              have hiv : (UScalar.cast UScalarTy.U64 i).val = c - 48 := by
                rw [U32.cast_U64_val_eq, hi, hc]
              cases ha : U64.checked_add m (UScalar.cast UScalarTy.U64 i) with
              | none =>
                rw [ha] at hadd
                exfalso; rw [hiv] at hadd; simp at hmv; omega
              | some a =>
                rw [ha] at hadd; obtain ⟨-, hav, -⟩ := hadd
                simp only
                rw [spec_ok]
                refine ⟨hinvG a d false (by simpa using hdv) ?_ (by simp) hnov, hrem⟩
                rw [hav, hiv]; simp at hmv; rw [hmv]
      · -- not a digit
        have hnd : ¬ (48 ≤ c'.val ∧ c'.val ≤ 57) := by
          rw [hc]; intro h'; exact hdg ((isDigitC_iff c).mpr h')
        have hc48 : ¬ c' = 48#u32 := by scalar_tac
        have h57' : 49#u32 ≤ c' → ¬ c' ≤ 57#u32 := fun _ => by scalar_tac
        by_cases h49 : 49#u32 ≤ c' <;> simp only [hc48, h49, h57', ↓reduceIte, not_false_eq_true]
        all_goals
          simp only [is_whitespace_eq, is_unit_char_eq, Std.bind_ok, hc]
          by_cases hw : isWS c = true
          · simp only [hw, ↓reduceIte]
            rw [frac_step_ws _ _ _ _ _ _ hw] at hT
            rw [spec_ok]
            exact ⟨⟨rest, acc, hA', by simp only; rw [← hoff']; exact hT, hnum, hden, hz, hlen, hdig,
              Or.inr hoff'.symm⟩, hrem⟩
          · simp only [hw, Bool.false_eq_true, ↓reduceIte]
            by_cases hu : isUnitC c = true
            · simp only [hu, ↓reduceIte]
              rw [frac_step_unit _ _ _ _ _ _ hu] at hT
              by_cases ha : acc = []
              · have hd1 : den = 1#u64 := (den_one_iff den _ hden).mpr (by simp [ha])
                simp only [hd1, ↓reduceIte]
                rw [spec_ok]; simp only [ha, ↓reduceIte] at hT; simp only; rw [← hT]
                exact ⟨_, rfl, rfl⟩
              · have hd1 : ¬ den = 1#u64 := fun he =>
                  ha (List.length_eq_zero_iff.mp ((den_one_iff den _ hden).mp he))
                simp only [hd1, ↓reduceIte]
                rw [spec_ok]; simp only [ha, ↓reduceIte] at hT; simp only; rw [← hT]
                have hoff1 : off1.val = offAt s.length ((c, oo) :: rest) := by
                  rcases hoff with h0 | h0
                  · exact absurd h0 ha
                  · exact h0
                refine ⟨_, _, _, rfl, fracOK_of num den acc ha hnum hden hlen hdig, hoff1, ?_, hA'⟩
                have : off1.val = pos1.val := by rw [hoff1, At_off hA]
                rw [this]; exact hA
            · simp only [hu, Bool.false_eq_true, ↓reduceIte]
              rw [frac_step_other _ _ _ _ _ _ (by simpa using hdg) (by simpa using hw)
                (by simpa using hu)] at hT
              rw [spec_ok]; simp only; rw [← hT]
              exact ⟨_, rfl, rfl⟩
  · exact ⟨cs, [], h, rfl, by simp [digval], by simp, by simp [digval], by simp, by simp, Or.inl rfl⟩

/-! ### `scan_number_adapted` -/

def FracRel : Option duration.FractionAdapted → Option (List Nat) → Prop
  | none, none => True
  | some f, some ds => FracOK f ds
  | _, _ => False

def RelNum (s : Slice U8)
    (r : core.result.Result (U64 × Option duration.FractionAdapted × Usize × Usize) duration.ErrorAdapted) :
    Res DErr NumOut → Prop
  | .err e => ∃ e', r = .Err e' ∧ absErr e' = e
  | .ok o => ∃ nv fr st p, r = .Ok (nv, fr, st, p) ∧ nv.val = o.n ∧ FracRel fr o.frac ∧
      st.val = offAt s.length o.r3 ∧ At s st.val o.r3 ∧ At s p.val o.r3.tail

def NumInv (s : Slice U8) (T : Res DErr NumOut) (st : Usize × U64 × Usize) : Prop :=
  st.2.2 = st.1 ∧ ∃ cs1, At s st.1.val cs1 ∧ scanNumberM s.length st.2.1.val cs1 = T

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      .ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      .ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

theorem from_residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (core.result.Result.Err e : core.result.Result Never E) =
      .ok (core.result.Result.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  simp [core.convert.FromSame.from]

theorem scan_number_spec (s : Slice U8) (pos : Usize) (n : U64) (cs : Chars) (h : At s pos.val cs) :
    duration.scan_number_adapted s pos n ⦃ r => RelNum s r (scanNumberM s.length n.val cs) ⦄ := by
  unfold duration.scan_number_adapted duration.scan_number_adapted_loop
  apply loop.spec_decr_nat (fun st : Usize × U64 × Usize => rem s st.1.val)
    (NumInv s (scanNumberM s.length n.val cs))
  · rintro ⟨pos1, n1, off1⟩ ⟨hoffeq, cs1, hA, hT⟩
    simp only at hoffeq hA hT; subst hoffeq
    simp only [uncurry_apply_pair, duration.scan_number_adapted_loop.body]
    apply spec_bind (next_char_spec s off1 cs1 hA); intro o ho
    match cs1, hA, hT, ho with
    | [], hA, hT, ho =>
      subst ho; dsimp only
      rw [scanNumberM_nil] at hT
      rw [spec_ok]; simp only; rw [← hT]
      exact ⟨_, _, _, _, rfl, rfl, trivial, by simp [offAt, At_len_nil hA], hA, hA⟩
    | (c, oo) :: rest, hA, hT, ho =>
      obtain ⟨c', p', rfl, hc, hlt, hA'⟩ := ho
      subst hc
      dsimp only
      simp only [uncurry_apply_pair, is_digit_eq, Std.bind_ok]
      have hrem : rem s p'.val < rem s off1.val := by rw [rem_of_At hA', rem_of_At hA]; simp
      have hoo : oo = off1.val := by have := At_off hA; simpa [offAt] using this
      by_cases hdg : isDigitC c'.val = true
      · rw [scanNumberM_digit _ _ _ _ _ hdg] at hT
        simp only [hdg, ↓reduceIte, lift, Std.bind_ok]
        have hcr := (isDigitC_iff _).mp hdg
        have hmul := U64.checked_mul_bv_spec n1 10#u64
        cases hm : U64.checked_mul n1 10#u64 with
        | none =>
          rw [hm] at hmul
          have hov : n1.val * 10 + (c'.val - 48) > U64MAX := by
            rw [← u64max_eq]; simp at hmul; omega
          simp only [hov, ↓reduceIte] at hT
          rw [spec_ok]; simp only; rw [← hT]; exact ⟨_, rfl, rfl⟩
        | some m =>
          rw [hm] at hmul; obtain ⟨-, hmv, -⟩ := hmul
          have hge : 48 ≤ c'.val := by omega
          step as ⟨i, hi⟩
          try simp only [lift, Std.bind_ok]
          have hadd := U64.checked_add_bv_spec m (UScalar.cast UScalarTy.U64 i)
          have hiv : (UScalar.cast UScalarTy.U64 i).val = c'.val - 48 := by
            rw [U32.cast_U64_val_eq, hi]
          simp at hmv
          cases ha : U64.checked_add m (UScalar.cast UScalarTy.U64 i) with
          | none =>
            rw [ha] at hadd
            have hov : n1.val * 10 + (c'.val - 48) > U64MAX := by
              rw [← u64max_eq]; rw [hiv, hmv] at hadd; omega
            simp only [hov, ↓reduceIte] at hT
            rw [spec_ok]; simp only; rw [← hT]; exact ⟨_, rfl, rfl⟩
          | some a =>
            rw [ha] at hadd; obtain ⟨hle, hav, -⟩ := hadd
            have hnov : ¬ n1.val * 10 + (c'.val - 48) > U64MAX := by
              rw [← u64max_eq]; rw [hiv, hmv] at hle; omega
            simp only [hnov, ↓reduceIte] at hT
            rw [spec_ok]
            refine ⟨⟨rfl, rest, hA', ?_⟩, hrem⟩
            simp only; rw [hav, hiv, hmv]; exact hT
      · simp only [hdg, Bool.false_eq_true, ↓reduceIte, is_whitespace_eq, Std.bind_ok]
        by_cases hw : isWS c'.val = true
        · rw [scanNumberM_ws _ _ _ _ _ hw] at hT
          simp only [hw, ↓reduceIte]
          rw [spec_ok]; exact ⟨⟨rfl, rest, hA', hT⟩, hrem⟩
        · rw [scanNumberM_other _ _ _ _ _ (by simpa using hdg) (by simpa using hw)] at hT
          simp only [hw, Bool.false_eq_true, ↓reduceIte, is_unit_char_eq, Std.bind_ok]
          by_cases hu : isUnitC c'.val = true
          · simp only [hu, ↓reduceIte] at hT ⊢
            rw [spec_ok]; simp only; rw [← hT]
            exact ⟨_, _, _, _, rfl, rfl, trivial, by simp [offAt, hoo], hA, hA'⟩
          · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hT ⊢
            by_cases hdot : c'.val = 46
            · have h46 : c' = 46#u32 := by scalar_tac
              simp only [h46, ↓reduceIte]
              simp only [hdot, ↓reduceIte] at hT
              rw [hoo] at hT
              apply spec_bind (frac_spec s p' off1 rest hA'); intro fr hfr
              cases hsf : scanFracObs RM s.length off1.val [] rest with
              | err e =>
                rw [hsf] at hfr hT
                obtain ⟨e', rfl, he'⟩ := hfr
                simp only [branch_err, Std.bind_ok, from_residual_err]
                rw [spec_ok]; simp only; rw [← hT]; exact ⟨e', rfl, he'⟩
              | ok v =>
                obtain ⟨ds, r3⟩ := v
                rw [hsf] at hfr hT
                obtain ⟨f, st, pp, rfl, hfok, hst, hAst, hA3⟩ := hfr
                simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
                rw [spec_ok]; simp only; rw [← hT]
                exact ⟨_, _, _, _, rfl, rfl, hfok, hst, hAst, hA3⟩
            · have h46 : ¬ c' = 46#u32 := by scalar_tac
              simp only [h46, ↓reduceIte]
              simp only [hdot, ↓reduceIte] at hT
              rw [spec_ok]; simp only; rw [← hT]
              exact ⟨_, rfl, by simp [absErr, hoo]⟩
  · exact ⟨rfl, cs, h, rfl⟩

/-! ### `scan_unit_adapted` -/

def RelUnit (s : Slice U8) (r : core.result.Result (Usize × Usize × Option U64) duration.ErrorAdapted) :
    Chars → Prop
  | [] => ∃ e p, r = .Ok (e, p, none) ∧ e.val = s.length ∧ At s p.val []
  | (c, o) :: r5 =>
    if isDigitC c then ∃ e p d, r = .Ok (e, p, some d) ∧ e.val = o ∧ d.val = c - 48 ∧ At s p.val r5
    else if isWS c then ∃ e p, r = .Ok (e, p, none) ∧ e.val = o ∧ At s p.val r5
    else ∃ e, r = .Err (.InvalidCharacter e) ∧ e.val = o

def UnitInv (s : Slice U8) (T : Chars) (st : Usize × Usize) : Prop :=
  st.2 = st.1 ∧ ∃ cs1, At s st.1.val cs1 ∧ cs1.dropWhile (fun p => isUnitC p.1) = T

theorem scan_unit_spec (s : Slice U8) (pos : Usize) (cs : Chars) (h : At s pos.val cs) :
    duration.scan_unit_adapted s pos ⦃ r => RelUnit s r (cs.dropWhile (fun p => isUnitC p.1)) ⦄ := by
  unfold duration.scan_unit_adapted duration.scan_unit_adapted_loop
  apply loop.spec_decr_nat (fun st : Usize × Usize => rem s st.1.val)
    (UnitInv s (cs.dropWhile (fun p => isUnitC p.1)))
  · rintro ⟨pos1, off1⟩ ⟨hoffeq, cs1, hA, hT⟩
    simp only at hoffeq hA hT; subst hoffeq
    simp only [uncurry_apply_pair, duration.scan_unit_adapted_loop.body]
    apply spec_bind (next_char_spec s off1 cs1 hA); intro o ho
    match cs1, hA, hT, ho with
    | [], hA, hT, ho =>
      subst ho; dsimp only
      rw [spec_ok]; simp only; rw [← hT]
      exact ⟨_, _, rfl, At_len_nil hA, hA⟩
    | (c, oo) :: rest, hA, hT, ho =>
      obtain ⟨c', p', rfl, hc, hlt, hA'⟩ := ho
      subst hc
      dsimp only
      simp only [uncurry_apply_pair, is_digit_eq, Std.bind_ok]
      have hrem : rem s p'.val < rem s off1.val := by rw [rem_of_At hA', rem_of_At hA]; simp
      have hoo : oo = off1.val := by have := At_off hA; simpa [offAt] using this
      by_cases hu : isUnitC c'.val = true
      · have hdg : isDigitC c'.val = false := by
          cases hx : isDigitC c'.val
          · rfl
          · rw [isUnit_of_digit hx] at hu; exact absurd hu (by simp)
        simp only [hdg, Bool.false_eq_true, ↓reduceIte, is_whitespace_eq, Std.bind_ok,
          isWS_of_unit hu, is_unit_char_eq, hu]
        rw [spec_ok]
        refine ⟨⟨rfl, rest, hA', ?_⟩, hrem⟩
        rw [← hT]; simp [List.dropWhile, hu]
      · have hT' : (c'.val, oo) :: rest = cs.dropWhile (fun p => isUnitC p.1) := by
          rw [← hT]; simp [List.dropWhile, hu]
        rw [← hT']
        by_cases hdg : isDigitC c'.val = true
        · have hge : 48 ≤ c'.val := by have := (isDigitC_iff _).mp hdg; omega
          simp only [hdg, ↓reduceIte]
          step*
          simp only [RelUnit, hdg, ↓reduceIte]
          refine ⟨_, _, _, rfl, hoo.symm, ?_, hA'⟩
          scalar_tac
        · simp only [hdg, Bool.false_eq_true, ↓reduceIte, is_whitespace_eq, Std.bind_ok]
          by_cases hw : isWS c'.val = true
          · simp only [hw, ↓reduceIte]
            rw [spec_ok]; simp only [RelUnit, hdg, hw, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, _, rfl, hoo.symm, hA'⟩
          · simp only [hw, Bool.false_eq_true, ↓reduceIte, is_unit_char_eq, Std.bind_ok, hu]
            rw [spec_ok]; simp only [RelUnit, hdg, hw, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, hoo.symm⟩
  · exact ⟨rfl, cs, h, rfl⟩

end HumantimeProofs
