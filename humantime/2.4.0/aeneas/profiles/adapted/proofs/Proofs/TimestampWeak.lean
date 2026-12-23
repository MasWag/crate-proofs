import Proofs.TimestampModel

open Aeneas Aeneas.Std Aeneas.Std.WP

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace HumantimeProofs
open humantime HumantimeSpec

/-- A Rust `Result<DurationAdapted, date::Error>` as a timestamp model outcome. -/
def resTs : core.result.Result duration.DurationAdapted date.Error → Res TErr (Nat × Nat)
  | .Ok d => .ok (d.secs.val, d.nanos.val)
  | .Err e => .err (errOf e)

theorem ne_val {x : U8} {c : U8} (h : (x != c) = true) : x.val ≠ c.val := by
  intro h'; simp at h; exact h (by scalar_tac)

theorem eq_val {x : U8} {c : U8} (h : ¬ (x != c) = true) : x.val = c.val := by
  simp at h; rw [h]

attribute [local step] two_digits_spec civil_days_spec suffix_nanos_spec

theorem at_eq (s : Slice U8) (i : Usize) (x : U8) (hi : i.val < s.length) (hx : x = s.val[i.val]'(by scalar_tac)) :
    at_ (bytes s) i.val = x.val := by
  rw [bytes_at s hi, hx]

/-- `duration_new_adapted` without a carry. -/
theorem duration_new_small (secs : U64) (nanos : U32) (h : nanos.val < 1000000000) :
    duration.duration_new_adapted secs nanos ⦃ d => d.secs = secs ∧ d.nanos = nanos ⦄ := by
  unfold duration.duration_new_adapted
  have : nanos < 1000000000#u32 := by scalar_tac
  simp [this]

/-- The 64-bit `max::SECONDS` constant. -/
theorem max_seconds_spec : date.max.SECONDS ⦃ v => v.val = 253402300799 ⦄ := by
  unfold date.max.SECONDS
  step*

attribute [local step] duration_new_small max_seconds_spec

theorem parse_weak_obs (s : Slice U8) :
    date.parse_rfc3339_weak_adapted s ⦃ r => resTs r = parseWeakObs (bytes s) ⦄ := by
  have hL := bytes_length s
  unfold date.parse_rfc3339_weak_adapted
  simp only [Slice.len]
  by_cases hlt : s.length < 19
  · have : Usize.ofNatCore s.val.length (by scalar_tac) < 19#usize := by scalar_tac
    simp only [this, ite_true]
    apply (spec_ok _).mpr
    rw [weak_len _ (by omega)]; rfl
  have h19 : 19 ≤ s.length := by omega
  have : ¬ Usize.ofNatCore s.val.length (by scalar_tac) < 19#usize := by scalar_tac
  simp only [this, ite_false]
  step as ⟨x4, hx4⟩
  have e4 : at_ (bytes s) 4 = x4.val := by simpa using at_eq s 4#usize x4 (by scalar_tac) hx4
  by_cases c4 : x4.val = 45
  swap
  · have : (x4 != 45#u8) = true := by simp; intro h; apply c4; scalar_tac
    simp only [this, ite_true]
    apply (spec_ok _).mpr
    rw [weak_sep _ (by omega) (by unfold SepOK; rw [e4]; omega)]; rfl
  have : (x4 != 45#u8) = false := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ite_false]
  step as ⟨x7, hx7⟩
  have e7 : at_ (bytes s) 7 = x7.val := by simpa using at_eq s 7#usize x7 (by scalar_tac) hx7
  by_cases c7 : x7.val = 45
  swap
  · have : (x7 != 45#u8) = true := by simp; intro h; apply c7; scalar_tac
    simp only [this, ite_true]
    apply (spec_ok _).mpr
    rw [weak_sep _ (by omega) (by unfold SepOK; rw [e7]; omega)]; rfl
  have : (x7 != 45#u8) = false := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ite_false]
  step as ⟨x10, hx10⟩
  have e10 : at_ (bytes s) 10 = x10.val := by simpa using at_eq s 10#usize x10 (by scalar_tac) hx10
  by_cases c84 : x10.val = 84
  · have : (x10 != 84#u8) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ite_false]
    step as ⟨x13, hx13⟩
    have e13 : at_ (bytes s) 13 = x13.val := by simpa using at_eq s 13#usize x13 (by scalar_tac) hx13
    by_cases c13 : x13.val = 58
    swap
    · have : (x13 != 58#u8) = true := by simp; intro h; apply c13; scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [weak_sep _ (by omega) (by unfold SepOK; rw [e13]; omega)]; rfl
    have : (x13 != 58#u8) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ite_false]
    step as ⟨x16, hx16⟩
    have e16 : at_ (bytes s) 16 = x16.val := by simpa using at_eq s 16#usize x16 (by scalar_tac) hx16
    by_cases c16 : x16.val = 58
    swap
    · have : (x16 != 58#u8) = true := by simp; intro h; apply c16; scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [weak_sep _ (by omega) (by unfold SepOK; rw [e16]; omega)]; rfl
    have : (x16 != 58#u8) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ite_false]
    have hsep : SepOK (bytes s) := ⟨by rw [e4]; exact c4, by rw [e7]; exact c7, Or.inl (by rw [e10]; exact c84), by rw [e13]; exact c13, by rw [e16]; exact c16⟩
    step as ⟨x0, hx0⟩
    have e0 : at_ (bytes s) 0 = x0.val := by simpa using at_eq s 0#usize x0 (by scalar_tac) hx0
    step as ⟨x1, hx1⟩
    have e1 : at_ (bytes s) 1 = x1.val := by simpa using at_eq s 1#usize x1 (by scalar_tac) hx1
    step with two_digits_spec as ⟨r0, h0a, h0b⟩
    step as ⟨cf0, hcf0⟩
    by_cases d0 : isDigitB x0.val ∧ isDigitB x1.val
    swap
    · rw [h0b d0] at hcf0
      subst hcf0
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d0
        exact ⟨by rw [← e0]; exact hd 0 (by decide), by rw [← e1]; exact hd 1 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v0, rfl, hv0⟩ := h0a d0.1 d0.2
    subst hcf0
    try simp only []
    have b0 : v0.val ≤ 99 := by have := d0; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨i8, hi8⟩
    step as ⟨x2, hx2⟩
    have e2 : at_ (bytes s) 2 = x2.val := by simpa using at_eq s 2#usize x2 (by scalar_tac) hx2
    step as ⟨x3, hx3⟩
    have e3 : at_ (bytes s) 3 = x3.val := by simpa using at_eq s 3#usize x3 (by scalar_tac) hx3
    step with two_digits_spec as ⟨r1, h1a, h1b⟩
    step as ⟨cf1, hcf1⟩
    by_cases d1 : isDigitB x2.val ∧ isDigitB x3.val
    swap
    · rw [h1b d1] at hcf1
      subst hcf1
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d1
        exact ⟨by rw [← e2]; exact hd 2 (by decide), by rw [← e3]; exact hd 3 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v1, rfl, hv1⟩ := h1a d1.1 d1.2
    subst hcf1
    try simp only []
    have b1 : v1.val ≤ 99 := by have := d1; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨year, hyear⟩
    step as ⟨x5, hx5⟩
    have e5 : at_ (bytes s) 5 = x5.val := by simpa using at_eq s 5#usize x5 (by scalar_tac) hx5
    step as ⟨x6, hx6⟩
    have e6 : at_ (bytes s) 6 = x6.val := by simpa using at_eq s 6#usize x6 (by scalar_tac) hx6
    step with two_digits_spec as ⟨r2, h2a, h2b⟩
    step as ⟨cf2, hcf2⟩
    by_cases d2 : isDigitB x5.val ∧ isDigitB x6.val
    swap
    · rw [h2b d2] at hcf2
      subst hcf2
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d2
        exact ⟨by rw [← e5]; exact hd 5 (by decide), by rw [← e6]; exact hd 6 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v2, rfl, hv2⟩ := h2a d2.1 d2.2
    subst hcf2
    try simp only []
    have b2 : v2.val ≤ 99 := by have := d2; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x8, hx8⟩
    have e8 : at_ (bytes s) 8 = x8.val := by simpa using at_eq s 8#usize x8 (by scalar_tac) hx8
    step as ⟨x9, hx9⟩
    have e9 : at_ (bytes s) 9 = x9.val := by simpa using at_eq s 9#usize x9 (by scalar_tac) hx9
    step with two_digits_spec as ⟨r3, h3a, h3b⟩
    step as ⟨cf3, hcf3⟩
    by_cases d3 : isDigitB x8.val ∧ isDigitB x9.val
    swap
    · rw [h3b d3] at hcf3
      subst hcf3
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d3
        exact ⟨by rw [← e8]; exact hd 8 (by decide), by rw [← e9]; exact hd 9 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v3, rfl, hv3⟩ := h3a d3.1 d3.2
    subst hcf3
    try simp only []
    have b3 : v3.val ≤ 99 := by have := d3; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x11, hx11⟩
    have e11 : at_ (bytes s) 11 = x11.val := by simpa using at_eq s 11#usize x11 (by scalar_tac) hx11
    step as ⟨x12, hx12⟩
    have e12 : at_ (bytes s) 12 = x12.val := by simpa using at_eq s 12#usize x12 (by scalar_tac) hx12
    step with two_digits_spec as ⟨r4, h4a, h4b⟩
    step as ⟨cf4, hcf4⟩
    by_cases d4 : isDigitB x11.val ∧ isDigitB x12.val
    swap
    · rw [h4b d4] at hcf4
      subst hcf4
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d4
        exact ⟨by rw [← e11]; exact hd 11 (by decide), by rw [← e12]; exact hd 12 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v4, rfl, hv4⟩ := h4a d4.1 d4.2
    subst hcf4
    try simp only []
    have b4 : v4.val ≤ 99 := by have := d4; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x14, hx14⟩
    have e14 : at_ (bytes s) 14 = x14.val := by simpa using at_eq s 14#usize x14 (by scalar_tac) hx14
    step as ⟨x15, hx15⟩
    have e15 : at_ (bytes s) 15 = x15.val := by simpa using at_eq s 15#usize x15 (by scalar_tac) hx15
    step with two_digits_spec as ⟨r5, h5a, h5b⟩
    step as ⟨cf5, hcf5⟩
    by_cases d5 : isDigitB x14.val ∧ isDigitB x15.val
    swap
    · rw [h5b d5] at hcf5
      subst hcf5
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d5
        exact ⟨by rw [← e14]; exact hd 14 (by decide), by rw [← e15]; exact hd 15 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v5, rfl, hv5⟩ := h5a d5.1 d5.2
    subst hcf5
    try simp only []
    have b5 : v5.val ≤ 99 := by have := d5; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x17, hx17⟩
    have e17 : at_ (bytes s) 17 = x17.val := by simpa using at_eq s 17#usize x17 (by scalar_tac) hx17
    step as ⟨x18, hx18⟩
    have e18 : at_ (bytes s) 18 = x18.val := by simpa using at_eq s 18#usize x18 (by scalar_tac) hx18
    step with two_digits_spec as ⟨r6, h6a, h6b⟩
    step as ⟨cf6, hcf6⟩
    by_cases d6 : isDigitB x17.val ∧ isDigitB x18.val
    swap
    · rw [h6b d6] at hcf6
      subst hcf6
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d6
        exact ⟨by rw [← e17]; exact hd 17 (by decide), by rw [← e18]; exact hd 18 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v6, rfl, hv6⟩ := h6a d6.1 d6.2
    subst hcf6
    try simp only []
    have b6 : v6.val ≤ 99 := by have := d6; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    have hdig : DigitsOK (bytes s) := by
      intro k hk
      simp only [digitPositions, List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [e0]; exact d0.1
      · rw [e1]; exact d0.2
      · rw [e2]; exact d1.1
      · rw [e3]; exact d1.2
      · rw [e5]; exact d2.1
      · rw [e6]; exact d2.2
      · rw [e8]; exact d3.1
      · rw [e9]; exact d3.2
      · rw [e11]; exact d4.1
      · rw [e12]; exact d4.2
      · rw [e14]; exact d5.1
      · rw [e15]; exact d5.2
      · rw [e17]; exact d6.1
      · rw [e18]; exact d6.2
    have hmodel : parseWeakObs (bytes s) =
        if FieldsOK year.val v2.val v3.val v4.val v5.val v6.val then
          resMapOk (fun ds => tsValue year.val v2.val v3.val v4.val v5.val v6.val ds) (suffixObs (bytes s))
        else .err .outOfRange := by
      rw [weak_fields _ (by omega) hsep hdig]
      have hy : num2 (bytes s) 0 * 100 + num2 (bytes s) 2 = year.val := by
        simp only [num2, e0, e1, e2, e3]; rw [hyear, hi8, hv0, hv1]
      have h2 : num2 (bytes s) 5 = v2.val := by simp only [num2, e5, e6]; rw [hv2]
      have h3 : num2 (bytes s) 8 = v3.val := by simp only [num2, e8, e9]; rw [hv3]
      have h4 : num2 (bytes s) 11 = v4.val := by simp only [num2, e11, e12]; rw [hv4]
      have h5 : num2 (bytes s) 14 = v5.val := by simp only [num2, e14, e15]; rw [hv5]
      have h6 : num2 (bytes s) 17 = v6.val := by simp only [num2, e17, e18]; rw [hv6]
      simp only [fieldsOf, hy, h2, h3, h4, h5, h6]
    by_cases rr : year.val < 1970
    · have : year < 1970#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.1.1; omega)]; rfl
    have : ¬ (year < 1970#u64) := by scalar_tac
    simp only [this, ite_false]
    by_cases rr : 23 < v4.val
    · have : v4 > 23#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.2.2.1; omega)]; rfl
    have : ¬ (v4 > 23#u64) := by scalar_tac
    simp only [this, ite_false]
    by_cases rr : 59 < v5.val
    · have : v5 > 59#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.2.2.2.1; omega)]; rfl
    have : ¬ (v5 > 59#u64) := by scalar_tac
    simp only [this, ite_false]
    by_cases rr : 60 < v6.val
    · have : v6 > 60#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.2.2.2.2; omega)]; rfl
    have : ¬ (v6 > 60#u64) := by scalar_tac
    simp only [this, ite_false]
    have hy2 : year.val ≤ 9999 := by scalar_tac
    obtain ⟨sec, hsec, hsecv⟩ : ∃ sec : U64, (if v6 = 60#u64 then (Result.ok 59#u64 : Result U64) else Result.ok v6) = Result.ok sec ∧
        sec.val = min v6.val 59 := by
      by_cases h60 : v6 = 60#u64
      · exact ⟨59#u64, by simp [h60], by simp [h60]⟩
      · exact ⟨v6, by simp [h60], by have : v6.val ≠ 60 := fun h => h60 (by scalar_tac); simp; omega⟩
    rw [hsec, Aeneas.Std.bind_ok]
    step with civil_days_spec as ⟨r7, h7a, h7b⟩
    step as ⟨cf7, hcf7⟩
    by_cases vd : 1 ≤ v2.val ∧ v2.val ≤ 12 ∧ 1 ≤ v3.val ∧ v3.val ≤ daysInMonth year.val v2.val
    swap
    · rw [h7b vd] at hcf7
      subst hcf7
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [hmodel, if_neg (by intro hf; apply vd; exact ⟨hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2.1, hf.1.2.2.2.2⟩)]
      simp [resTs, errOf]
    obtain ⟨v7, rfl, hv7⟩ := h7a vd.1 vd.2.1 vd.2.2.1 vd.2.2.2
    subst hcf7
    try simp only []
    have hfok : FieldsOK year.val v2.val v3.val v4.val v5.val v6.val :=
      ⟨⟨by scalar_tac, vd.1, vd.2.1, vd.2.2.1, vd.2.2.2⟩, hy2, by scalar_tac, by scalar_tac, by scalar_tac⟩
    rw [hmodel, if_pos hfok]
    have hT := tsValue_le year.val v2.val v3.val v4.val v5.val v6.val [] hfok
    simp only [tsValue] at hT
    step as ⟨i21, hi21⟩
    step as ⟨i22, hi22⟩
    step as ⟨i23, hi23⟩
    step as ⟨time, htime⟩
    step with suffix_nanos_spec as ⟨r8, h8⟩
    step as ⟨cf8, hcf8⟩
    cases r8 with
    | Err e8 =>
      simp only at hcf8
      subst hcf8
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      cases hsx : suffixObs (bytes s) <;> simp_all [resTs, errOf, resMapOk, resU32]
    | Ok v8 =>
      simp only at hcf8
      subst hcf8
      try simp only []
      cases hsx : suffixObs (bytes s) with
      | err e => simp [hsx, resMapOk, resU32] at h8
      | ok ds =>
        have hn : nanosOfFrac ds = v8.val := by simp [hsx, resMapOk, resU32] at h8; omega
        have hnl := suffixObs_nanos_lt _ _ hsx
        step*
        all_goals (simp_all [resTs, resMapOk, tsValue]; try scalar_tac)
  · have : (x10 != 84#u8) = true := by simp; intro h; apply c84; scalar_tac
    simp only [this, ite_true]
    by_cases c32 : x10.val = 32
    swap
    · have : (x10 != 32#u8) = true := by simp; intro h; apply c32; scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [weak_sep _ (by omega) (by unfold SepOK; rw [e10]; omega)]; rfl
    have : (x10 != 32#u8) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ite_false]
    step as ⟨x13, hx13⟩
    have e13 : at_ (bytes s) 13 = x13.val := by simpa using at_eq s 13#usize x13 (by scalar_tac) hx13
    by_cases c13 : x13.val = 58
    swap
    · have : (x13 != 58#u8) = true := by simp; intro h; apply c13; scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [weak_sep _ (by omega) (by unfold SepOK; rw [e13]; omega)]; rfl
    have : (x13 != 58#u8) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ite_false]
    step as ⟨x16, hx16⟩
    have e16 : at_ (bytes s) 16 = x16.val := by simpa using at_eq s 16#usize x16 (by scalar_tac) hx16
    by_cases c16 : x16.val = 58
    swap
    · have : (x16 != 58#u8) = true := by simp; intro h; apply c16; scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [weak_sep _ (by omega) (by unfold SepOK; rw [e16]; omega)]; rfl
    have : (x16 != 58#u8) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ite_false]
    have hsep : SepOK (bytes s) := ⟨by rw [e4]; exact c4, by rw [e7]; exact c7, Or.inr (by rw [e10]; exact c32), by rw [e13]; exact c13, by rw [e16]; exact c16⟩
    step as ⟨x0, hx0⟩
    have e0 : at_ (bytes s) 0 = x0.val := by simpa using at_eq s 0#usize x0 (by scalar_tac) hx0
    step as ⟨x1, hx1⟩
    have e1 : at_ (bytes s) 1 = x1.val := by simpa using at_eq s 1#usize x1 (by scalar_tac) hx1
    step with two_digits_spec as ⟨r0, h0a, h0b⟩
    step as ⟨cf0, hcf0⟩
    by_cases d0 : isDigitB x0.val ∧ isDigitB x1.val
    swap
    · rw [h0b d0] at hcf0
      subst hcf0
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d0
        exact ⟨by rw [← e0]; exact hd 0 (by decide), by rw [← e1]; exact hd 1 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v0, rfl, hv0⟩ := h0a d0.1 d0.2
    subst hcf0
    try simp only []
    have b0 : v0.val ≤ 99 := by have := d0; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨i8, hi8⟩
    step as ⟨x2, hx2⟩
    have e2 : at_ (bytes s) 2 = x2.val := by simpa using at_eq s 2#usize x2 (by scalar_tac) hx2
    step as ⟨x3, hx3⟩
    have e3 : at_ (bytes s) 3 = x3.val := by simpa using at_eq s 3#usize x3 (by scalar_tac) hx3
    step with two_digits_spec as ⟨r1, h1a, h1b⟩
    step as ⟨cf1, hcf1⟩
    by_cases d1 : isDigitB x2.val ∧ isDigitB x3.val
    swap
    · rw [h1b d1] at hcf1
      subst hcf1
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d1
        exact ⟨by rw [← e2]; exact hd 2 (by decide), by rw [← e3]; exact hd 3 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v1, rfl, hv1⟩ := h1a d1.1 d1.2
    subst hcf1
    try simp only []
    have b1 : v1.val ≤ 99 := by have := d1; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨year, hyear⟩
    step as ⟨x5, hx5⟩
    have e5 : at_ (bytes s) 5 = x5.val := by simpa using at_eq s 5#usize x5 (by scalar_tac) hx5
    step as ⟨x6, hx6⟩
    have e6 : at_ (bytes s) 6 = x6.val := by simpa using at_eq s 6#usize x6 (by scalar_tac) hx6
    step with two_digits_spec as ⟨r2, h2a, h2b⟩
    step as ⟨cf2, hcf2⟩
    by_cases d2 : isDigitB x5.val ∧ isDigitB x6.val
    swap
    · rw [h2b d2] at hcf2
      subst hcf2
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d2
        exact ⟨by rw [← e5]; exact hd 5 (by decide), by rw [← e6]; exact hd 6 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v2, rfl, hv2⟩ := h2a d2.1 d2.2
    subst hcf2
    try simp only []
    have b2 : v2.val ≤ 99 := by have := d2; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x8, hx8⟩
    have e8 : at_ (bytes s) 8 = x8.val := by simpa using at_eq s 8#usize x8 (by scalar_tac) hx8
    step as ⟨x9, hx9⟩
    have e9 : at_ (bytes s) 9 = x9.val := by simpa using at_eq s 9#usize x9 (by scalar_tac) hx9
    step with two_digits_spec as ⟨r3, h3a, h3b⟩
    step as ⟨cf3, hcf3⟩
    by_cases d3 : isDigitB x8.val ∧ isDigitB x9.val
    swap
    · rw [h3b d3] at hcf3
      subst hcf3
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d3
        exact ⟨by rw [← e8]; exact hd 8 (by decide), by rw [← e9]; exact hd 9 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v3, rfl, hv3⟩ := h3a d3.1 d3.2
    subst hcf3
    try simp only []
    have b3 : v3.val ≤ 99 := by have := d3; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x11, hx11⟩
    have e11 : at_ (bytes s) 11 = x11.val := by simpa using at_eq s 11#usize x11 (by scalar_tac) hx11
    step as ⟨x12, hx12⟩
    have e12 : at_ (bytes s) 12 = x12.val := by simpa using at_eq s 12#usize x12 (by scalar_tac) hx12
    step with two_digits_spec as ⟨r4, h4a, h4b⟩
    step as ⟨cf4, hcf4⟩
    by_cases d4 : isDigitB x11.val ∧ isDigitB x12.val
    swap
    · rw [h4b d4] at hcf4
      subst hcf4
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d4
        exact ⟨by rw [← e11]; exact hd 11 (by decide), by rw [← e12]; exact hd 12 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v4, rfl, hv4⟩ := h4a d4.1 d4.2
    subst hcf4
    try simp only []
    have b4 : v4.val ≤ 99 := by have := d4; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x14, hx14⟩
    have e14 : at_ (bytes s) 14 = x14.val := by simpa using at_eq s 14#usize x14 (by scalar_tac) hx14
    step as ⟨x15, hx15⟩
    have e15 : at_ (bytes s) 15 = x15.val := by simpa using at_eq s 15#usize x15 (by scalar_tac) hx15
    step with two_digits_spec as ⟨r5, h5a, h5b⟩
    step as ⟨cf5, hcf5⟩
    by_cases d5 : isDigitB x14.val ∧ isDigitB x15.val
    swap
    · rw [h5b d5] at hcf5
      subst hcf5
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d5
        exact ⟨by rw [← e14]; exact hd 14 (by decide), by rw [← e15]; exact hd 15 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v5, rfl, hv5⟩ := h5a d5.1 d5.2
    subst hcf5
    try simp only []
    have b5 : v5.val ≤ 99 := by have := d5; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    step as ⟨x17, hx17⟩
    have e17 : at_ (bytes s) 17 = x17.val := by simpa using at_eq s 17#usize x17 (by scalar_tac) hx17
    step as ⟨x18, hx18⟩
    have e18 : at_ (bytes s) 18 = x18.val := by simpa using at_eq s 18#usize x18 (by scalar_tac) hx18
    step with two_digits_spec as ⟨r6, h6a, h6b⟩
    step as ⟨cf6, hcf6⟩
    by_cases d6 : isDigitB x17.val ∧ isDigitB x18.val
    swap
    · rw [h6b d6] at hcf6
      subst hcf6
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [weak_digit _ (by omega) hsep (by
        intro hd; apply d6
        exact ⟨by rw [← e17]; exact hd 17 (by decide), by rw [← e18]; exact hd 18 (by decide)⟩)]
      simp [resTs, errOf]
    obtain ⟨v6, rfl, hv6⟩ := h6a d6.1 d6.2
    subst hcf6
    try simp only []
    have b6 : v6.val ≤ 99 := by have := d6; simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    have hdig : DigitsOK (bytes s) := by
      intro k hk
      simp only [digitPositions, List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [e0]; exact d0.1
      · rw [e1]; exact d0.2
      · rw [e2]; exact d1.1
      · rw [e3]; exact d1.2
      · rw [e5]; exact d2.1
      · rw [e6]; exact d2.2
      · rw [e8]; exact d3.1
      · rw [e9]; exact d3.2
      · rw [e11]; exact d4.1
      · rw [e12]; exact d4.2
      · rw [e14]; exact d5.1
      · rw [e15]; exact d5.2
      · rw [e17]; exact d6.1
      · rw [e18]; exact d6.2
    have hmodel : parseWeakObs (bytes s) =
        if FieldsOK year.val v2.val v3.val v4.val v5.val v6.val then
          resMapOk (fun ds => tsValue year.val v2.val v3.val v4.val v5.val v6.val ds) (suffixObs (bytes s))
        else .err .outOfRange := by
      rw [weak_fields _ (by omega) hsep hdig]
      have hy : num2 (bytes s) 0 * 100 + num2 (bytes s) 2 = year.val := by
        simp only [num2, e0, e1, e2, e3]; rw [hyear, hi8, hv0, hv1]
      have h2 : num2 (bytes s) 5 = v2.val := by simp only [num2, e5, e6]; rw [hv2]
      have h3 : num2 (bytes s) 8 = v3.val := by simp only [num2, e8, e9]; rw [hv3]
      have h4 : num2 (bytes s) 11 = v4.val := by simp only [num2, e11, e12]; rw [hv4]
      have h5 : num2 (bytes s) 14 = v5.val := by simp only [num2, e14, e15]; rw [hv5]
      have h6 : num2 (bytes s) 17 = v6.val := by simp only [num2, e17, e18]; rw [hv6]
      simp only [fieldsOf, hy, h2, h3, h4, h5, h6]
    by_cases rr : year.val < 1970
    · have : year < 1970#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.1.1; omega)]; rfl
    have : ¬ (year < 1970#u64) := by scalar_tac
    simp only [this, ite_false]
    by_cases rr : 23 < v4.val
    · have : v4 > 23#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.2.2.1; omega)]; rfl
    have : ¬ (v4 > 23#u64) := by scalar_tac
    simp only [this, ite_false]
    by_cases rr : 59 < v5.val
    · have : v5 > 59#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.2.2.2.1; omega)]; rfl
    have : ¬ (v5 > 59#u64) := by scalar_tac
    simp only [this, ite_false]
    by_cases rr : 60 < v6.val
    · have : v6 > 60#u64 := by scalar_tac
      simp only [this, ite_true]
      apply (spec_ok _).mpr
      rw [hmodel, if_neg (by intro hf; have := hf.2.2.2.2; omega)]; rfl
    have : ¬ (v6 > 60#u64) := by scalar_tac
    simp only [this, ite_false]
    have hy2 : year.val ≤ 9999 := by scalar_tac
    obtain ⟨sec, hsec, hsecv⟩ : ∃ sec : U64, (if v6 = 60#u64 then (Result.ok 59#u64 : Result U64) else Result.ok v6) = Result.ok sec ∧
        sec.val = min v6.val 59 := by
      by_cases h60 : v6 = 60#u64
      · exact ⟨59#u64, by simp [h60], by simp [h60]⟩
      · exact ⟨v6, by simp [h60], by have : v6.val ≠ 60 := fun h => h60 (by scalar_tac); simp; omega⟩
    rw [hsec, Aeneas.Std.bind_ok]
    step with civil_days_spec as ⟨r7, h7a, h7b⟩
    step as ⟨cf7, hcf7⟩
    by_cases vd : 1 ≤ v2.val ∧ v2.val ≤ 12 ∧ 1 ≤ v3.val ∧ v3.val ≤ daysInMonth year.val v2.val
    swap
    · rw [h7b vd] at hcf7
      subst hcf7
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      rw [hmodel, if_neg (by intro hf; apply vd; exact ⟨hf.1.2.1, hf.1.2.2.1, hf.1.2.2.2.1, hf.1.2.2.2.2⟩)]
      simp [resTs, errOf]
    obtain ⟨v7, rfl, hv7⟩ := h7a vd.1 vd.2.1 vd.2.2.1 vd.2.2.2
    subst hcf7
    try simp only []
    have hfok : FieldsOK year.val v2.val v3.val v4.val v5.val v6.val :=
      ⟨⟨by scalar_tac, vd.1, vd.2.1, vd.2.2.1, vd.2.2.2⟩, hy2, by scalar_tac, by scalar_tac, by scalar_tac⟩
    rw [hmodel, if_pos hfok]
    have hT := tsValue_le year.val v2.val v3.val v4.val v5.val v6.val [] hfok
    simp only [tsValue] at hT
    step as ⟨i21, hi21⟩
    step as ⟨i22, hi22⟩
    step as ⟨i23, hi23⟩
    step as ⟨time, htime⟩
    step with suffix_nanos_spec as ⟨r8, h8⟩
    step as ⟨cf8, hcf8⟩
    cases r8 with
    | Err e8 =>
      simp only at hcf8
      subst hcf8
      try simp only []
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_ok, spec_ok]
      cases hsx : suffixObs (bytes s) <;> simp_all [resTs, errOf, resMapOk, resU32]
    | Ok v8 =>
      simp only at hcf8
      subst hcf8
      try simp only []
      cases hsx : suffixObs (bytes s) with
      | err e => simp [hsx, resMapOk, resU32] at h8
      | ok ds =>
        have hn : nanosOfFrac ds = v8.val := by simp [hsx, resMapOk, resU32] at h8; omega
        have hnl := suffixObs_nanos_lt _ _ hsx
        step*
        all_goals (simp_all [resTs, resMapOk, tsValue]; try scalar_tac)


end HumantimeProofs
