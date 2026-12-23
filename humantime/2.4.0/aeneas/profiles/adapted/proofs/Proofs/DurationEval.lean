import Proofs.DurationUnit

/-! Duration parser, evaluation layer: `duration_new_adapted`, `add_current_adapted`,
`int_part_adapted`, `frac_part_adapted` and `parse_unit_adapted` against the
model's `addPart` and `evalSpan` (release mode). Panics are tracked with `Out`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

/-! ### Outcomes with panics -/

/-- `m` returns a value satisfying `P`, or panics and `F` holds. -/
def Out {α : Type} (m : Result α) (P : α → Prop) (F : Prop) : Prop :=
  (∃ a, m = .ok a ∧ P a) ∨ (m = .fail .panic ∧ F)

theorem Out_of_spec {α : Type} {m : Result α} {P : α → Prop} {F : Prop} (h : m ⦃ P ⦄) : Out m P F :=
  Or.inl (ok_of_spec h)

theorem Out_ok {α : Type} {a : α} {P : α → Prop} {F : Prop} (h : P a) : Out (.ok a) P F :=
  Or.inl ⟨a, rfl, h⟩

theorem Out_bind {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop} {F : Prop}
    (h : Out m P F) (hf : ∀ a, P a → Out (f a) Q F) : Out (Std.bind m f) Q F := by
  rcases h with ⟨a, rfl, ha⟩ | ⟨hm, hF⟩
  · rw [Std.bind_ok]; exact hf a ha
  · rw [hm, Std.bind_fail]; exact Or.inr ⟨rfl, hF⟩

theorem Out_bind' {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    {F1 F : Prop} (h : Out m P F1) (hF : F1 → F) (hf : ∀ a, P a → Out (f a) Q F) :
    Out (Std.bind m f) Q F := by
  rcases h with ⟨a, rfl, ha⟩ | ⟨hm, hF1⟩
  · rw [Std.bind_ok]; exact hf a ha
  · rw [hm, Std.bind_fail]; exact Or.inr ⟨rfl, hF hF1⟩

theorem Out_mono {α : Type} {m : Result α} {P Q : α → Prop} {F G : Prop} (h : Out m P F)
    (hPQ : ∀ a, P a → Q a) (hFG : F → G) : Out m Q G := by
  rcases h with ⟨a, ha, hp⟩ | ⟨hm, hF⟩
  · exact Or.inl ⟨a, ha, hPQ a hp⟩
  · exact Or.inr ⟨hm, hFG hF⟩

/-- Loop-body postcondition: a final value satisfies `Q`; a continuation keeps the
invariant and decreases the measure. -/
@[reducible] def loopPost {α β : Type} (Q : β → Prop) (inv : α → Prop) (measure : α → Nat) (x : α) :
    ControlFlow α β → Prop
  | .done y => Q y
  | .cont x' => inv x' ∧ measure x' < measure x

theorem loop_out {α β : Type} (body : α → Result (ControlFlow α β)) (measure : α → Nat)
    (inv : α → Prop) (Q : β → Prop) (F : Prop)
    (hb : ∀ x, inv x → Out (body x) (loopPost Q inv measure x) F) :
    ∀ x, inv x → Out (loop body x) Q F := by
  intro x
  induction hm : measure x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    intro hx
    rw [loop.eq_1]
    apply Out_bind (hb x hx)
    intro r hr
    cases r with
    | cont x' => exact ih (measure x') (hm ▸ hr.2) x' rfl hr.1
    | done y => exact Out_ok hr

/-! ### Checked arithmetic helpers -/

theorem add_adapted_cases (a b : U64) :
    (U64.max < a.val + b.val ∧
      duration.add_adapted a b = .ok (.Err duration.ErrorAdapted.NumberOverflow)) ∨
    (∃ z : U64, z.val = a.val + b.val ∧ a.val + b.val ≤ U64.max ∧
      duration.add_adapted a b = .ok (.Ok z)) := by
  have h := U64.checked_add_bv_spec a b
  unfold duration.add_adapted
  simp only [lift, Std.bind_ok]
  cases hc : U64.checked_add a b with
  | none => rw [hc] at h; exact Or.inl ⟨h, rfl⟩
  | some z => rw [hc] at h; exact Or.inr ⟨z, h.2.1, h.1, rfl⟩

theorem mul_adapted_cases (a b : U64) :
    (U64.max < a.val * b.val ∧
      duration.mul_adapted a b = .ok (.Err duration.ErrorAdapted.NumberOverflow)) ∨
    (∃ z : U64, z.val = a.val * b.val ∧ a.val * b.val ≤ U64.max ∧
      duration.mul_adapted a b = .ok (.Ok z)) := by
  have h := U64.checked_mul_bv_spec a b
  unfold duration.mul_adapted
  simp only [lift, Std.bind_ok]
  cases hc : U64.checked_mul a b with
  | none => rw [hc] at h; exact Or.inl ⟨h, rfl⟩
  | some z => rw [hc] at h; exact Or.inr ⟨z, h.2.1, h.1, rfl⟩

theorem div_adapted_cases (a b : U64) (hb : 0 < b.val) :
    (a.val % b.val ≠ 0 ∧
      duration.div_adapted a b = .ok (.Err duration.ErrorAdapted.NumberOverflow)) ∨
    (∃ q : U64, q.val = a.val / b.val ∧ a.val % b.val = 0 ∧
      duration.div_adapted a b = .ok (.Ok q)) := by
  unfold duration.div_adapted
  have hnz : b.val ≠ 0 := by omega
  obtain ⟨i, hieq, hi⟩ := ok_of_spec (U64.rem_spec a hnz)
  simp only [hieq, Std.bind_ok, bind_tc_ok]
  by_cases h0 : i = 0#u64
  · have : a.val % b.val = 0 := by rw [← hi]; simp [h0]
    simp only [h0, ↓reduceIte]
    obtain ⟨q, hqeq, hq⟩ := ok_of_spec (U64.div_spec a hnz)
    simp only [hqeq, Std.bind_ok, bind_tc_ok]
    exact Or.inr ⟨q, hq, this, by trivial⟩
  · have : a.val % b.val ≠ 0 := by rw [← hi]; intro h; apply h0; scalar_tac
    simp only [h0, ↓reduceIte]
    exact Or.inl ⟨this, by trivial⟩

/-! ### `duration_new_adapted` (trusted model of `Duration::new`) -/

theorem duration_new_out (secs : U64) (nanos : U32) (h : nanos.val ≤ NS) :
    Out (duration.duration_new_adapted secs nanos)
      (fun d => d.nanos.val < NS ∧ d.secs.val * NS + d.nanos.val = secs.val * NS + nanos.val)
      (secs.val = U64MAX ∧ nanos.val = NS) := by
  unfold duration.duration_new_adapted
  by_cases hlt : nanos < 1000000000#u32
  · simp only [hlt, ↓reduceIte]
    exact Out_ok ⟨by simp [NS]; scalar_tac, rfl⟩
  · have he : nanos.val = NS := by simp [NS] at h ⊢; scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hieq, hi⟩ := ok_of_spec (U32.div_spec nanos (y := 1000000000#u32) (by simp))
    simp only [hieq, lift, Std.bind_ok, bind_tc_ok]
    have hcast : (UScalar.cast UScalarTy.U64 i).val = 1 := by
      simp [NS] at he; simp [U32.cast_U64_val_eq, hi, he]
    have hc := U64.checked_add_bv_spec secs (UScalar.cast UScalarTy.U64 i)
    cases hca : U64.checked_add secs (UScalar.cast UScalarTy.U64 i) with
    | none =>
      rw [hca] at hc; rw [hcast, u64max_eq] at hc
      simp only
      exact Or.inr ⟨rfl, by simp [U64MAX] at hc ⊢; scalar_tac, he⟩
    | some z =>
      rw [hca] at hc; obtain ⟨-, hz, -⟩ := hc
      simp only
      obtain ⟨r, hreq, hr⟩ := ok_of_spec (U32.rem_spec nanos (y := 1000000000#u32) (by simp))
      simp only [hreq, Std.bind_ok, bind_tc_ok]
      apply Out_ok
      simp only
      rw [hr, hz, hcast, he]; simp [NS]; ring

/-! ### `addPart` outcomes -/

theorem addPart_r7 {acc a b : Nat} (h : acc % NS + b > U64MAX) :
    addPart RM acc a b = some (.err .numberOverflow) := by
  simp [addPart, RM, releaseMode, h]

theorem addPart_ok {acc a b : Nat} (h1 : acc % NS + b ≤ U64MAX) (h2 : acc + a * NS + b ≤ DURMAX) :
    addPart RM acc a b = some (.ok (acc + a * NS + b)) := by
  simp [addPart, RM, releaseMode, h2, show ¬ acc % NS + b > U64MAX by omega]

theorem addPart_ovf {acc a b : Nat} (h1 : acc % NS + b ≤ U64MAX) (h2 : acc + a * NS + b > DURMAX)
    (h3 : ¬ (acc % NS + b = NS ∧ acc + a * NS + b = (U64MAX + 1) * NS)) :
    addPart RM acc a b = some (.err .numberOverflow) := by
  simp only [addPart, RM, releaseMode, true_and]
  rw [if_neg (by omega), if_neg (by omega), if_neg h3]

theorem addPart_panic {acc a b : Nat} (h1 : acc % NS + b = NS) (h2 : acc + a * NS + b = (U64MAX + 1) * NS) :
    addPart RM acc a b = none := by
  simp only [addPart, RM, releaseMode, true_and]
  rw [if_neg (by simp [NS, U64MAX] at *; omega), if_neg (by simp [NS, U64MAX, DURMAX] at *; omega),
    if_pos ⟨h1, h2⟩]

/-- Close a goal of linear arithmetic over the duration constants. -/
macro "dur_arith" : tactic => `(tactic| (
  (try simp only [u64max_eq, UScalar.ofNatCore_val_eq, U32.cast_U64_val_eq] at *)
  (try simp only [NS, U64MAX, DURMAX] at *)
  omega))

/-! ### `add_current_adapted` -/

/-- The release accumulator represents the model's running total. -/
def OutRel (out : duration.DurationAdapted) (acc : Nat) : Prop :=
  out.nanos.val < NS ∧ acc = out.secs.val * NS + out.nanos.val

/-- A release `Result<Duration, Error>` represents a model result. -/
def RelD (r : core.result.Result duration.DurationAdapted duration.ErrorAdapted) (v : Res DErr Nat) : Prop :=
  match r with
  | .Ok d => d.nanos.val < NS ∧ v = .ok (d.secs.val * NS + d.nanos.val)
  | .Err e => v = .err (absErr e)

theorem add_current_out (sec nsec : U64) (out : duration.DurationAdapted) (acc : Nat)
    (h : OutRel out acc) :
    Out (duration.add_current_adapted sec nsec out)
      (fun r => ∃ v, addPart RM acc sec.val nsec.val = some v ∧ RelD r v)
      (addPart RM acc sec.val nsec.val = none) := by
  obtain ⟨hn, hacc⟩ := h
  have hsec : sec.val ≤ U64.max := by scalar_tac
  have hnsec : nsec.val ≤ U64.max := by scalar_tac
  have hos : out.secs.val ≤ U64.max := by scalar_tac
  unfold duration.add_current_adapted
  simp only [lift, Std.bind_ok, bind_tc_ok]
  have hcn := U32.cast_U64_val_eq out.nanos
  rcases add_adapted_cases (UScalar.cast UScalarTy.U64 out.nanos) nsec with ⟨hov, heq⟩ | ⟨z, hz, hle, heq⟩
  · rw [heq]; simp only [Std.bind_ok, bind_tc_ok, branch_err, from_residual_err]
    apply Out_ok
    refine ⟨_, addPart_r7 ?_, rfl⟩
    rw [hcn, u64max_eq] at hov; simp only [NS, U64MAX] at hn hacc hov ⊢; omega
  · rw [heq]; simp only [Std.bind_ok, bind_tc_ok, branch_ok]
    rw [hcn] at hz
    by_cases hgt : z > 1000000000#u64
    · simp only [hgt, ↓reduceIte]
      have hzv : z.val > 1000000000 := by scalar_tac
      obtain ⟨i1, hi1eq, hi1⟩ := ok_of_spec (U64.div_spec z (y := 1000000000#u64) (by simp))
      simp only [hi1eq, Std.bind_ok, bind_tc_ok]
      simp only [UScalar.ofNatCore_val_eq] at hi1
      rcases add_adapted_cases sec i1 with ⟨hov1, heq1⟩ | ⟨v1, hv1, hle1, heq1⟩
      · rw [heq1]; simp only [Std.bind_ok, bind_tc_ok, branch_err, from_residual_err]
        apply Out_ok
        refine ⟨_, addPart_ovf ?_ ?_ ?_, rfl⟩ <;> dur_arith
      · rw [heq1]; simp only [Std.bind_ok, bind_tc_ok, branch_ok]
        obtain ⟨n1, hn1eq, hn1⟩ := ok_of_spec (U64.rem_spec z (y := 1000000000#u64) (by simp))
        simp only [hn1eq, Std.bind_ok, bind_tc_ok]
        simp only [UScalar.ofNatCore_val_eq] at hn1
        rcases add_adapted_cases out.secs v1 with ⟨hov2, heq2⟩ | ⟨v2, hv2, hle2, heq2⟩
        · rw [heq2]; simp only [Std.bind_ok, bind_tc_ok, branch_err, from_residual_err]
          apply Out_ok
          refine ⟨_, addPart_ovf ?_ ?_ ?_, rfl⟩ <;> dur_arith
        · rw [heq2]; simp only [Std.bind_ok, bind_tc_ok, branch_ok, lift]
          have hc32 : (UScalar.cast UScalarTy.U32 n1).val = z.val % 1000000000 := by
            rw [UScalar.cast_val_eq, hn1]; simp; omega
          have hdn := duration_new_out v2 (UScalar.cast UScalarTy.U32 n1) (by rw [hc32]; simp [NS]; omega)
          apply Out_bind' hdn (fun hF => absurd hF.2 (by rw [hc32]; simp [NS]; omega))
          · intro d ⟨hdn1, hdv⟩
            apply Out_ok
            refine ⟨_, addPart_ok ?_ ?_, hdn1, ?_⟩
            · dur_arith
            · rw [hc32] at hdv; have : d.secs.val ≤ U64.max := by scalar_tac
              dur_arith
            · rw [hc32] at hdv; congr 1; dur_arith
    · simp only [hgt, ↓reduceIte]
      have hzv : z.val ≤ 1000000000 := by scalar_tac
      rcases add_adapted_cases out.secs sec with ⟨hov1, heq1⟩ | ⟨v1, hv1, hle1, heq1⟩
      · rw [heq1]; simp only [Std.bind_ok, bind_tc_ok, branch_err, from_residual_err]
        apply Out_ok
        refine ⟨_, addPart_ovf ?_ ?_ ?_, rfl⟩ <;> dur_arith
      · rw [heq1]; simp only [Std.bind_ok, bind_tc_ok, branch_ok, lift]
        have hc32 : (UScalar.cast UScalarTy.U32 z).val = z.val := by
          rw [UScalar.cast_val_eq]; simp; omega
        have hdn := duration_new_out v1 (UScalar.cast UScalarTy.U32 z) (by rw [hc32]; simp [NS]; omega)
        apply Out_bind' hdn (fun hF => addPart_panic (by rw [hc32] at hF; dur_arith)
          (by rw [hc32] at hF; dur_arith))
        · intro d ⟨hdn1, hdv⟩
          apply Out_ok
          refine ⟨_, addPart_ok ?_ ?_, hdn1, ?_⟩
          · dur_arith
          · rw [hc32] at hdv; have : d.secs.val ≤ U64.max := by scalar_tac
            dur_arith
          · rw [hc32] at hdv; congr 1; dur_arith

/-! ### `int_part_adapted` and `frac_part_adapted` -/

/-- The release's integer multiplier per unit (seconds for `s` and above,
nanoseconds below). -/
def intFac : UnitK → Nat
  | .ns => 1 | .us => 1000 | .ms => 1000000 | .s => 1 | .min => 60
  | .h => 3600 | .d => 86400 | .w => 604800 | .mo => 2630016 | .y => 31557600

def IntPost (k : UnitK) (n : Nat) (r : core.result.Result (U64 × U64) duration.ErrorAdapted) : Prop :=
  if n * intFac k > U64MAX then r = .Err .NumberOverflow
  else ∃ a b : U64, r = .Ok (a, b) ∧ a.val = (if subSecond k then 0 else n * intFac k) ∧
    b.val = (if subSecond k then n * intFac k else 0)

macro "int_case " a:term:max b:term:max : tactic => `(tactic| (
  rcases mul_adapted_cases $a $b with ⟨hov, heq⟩ | ⟨z, hz, hle, heq⟩ <;> rw [heq] <;>
  simp only [Std.bind_ok, bind_tc_ok, branch_ok, branch_err, from_residual_err] <;> rw [spec_ok] <;>
  simp (config := {decide := true}) only [IntPost, intFac, subSecond, scaleNs, NS, ↓reduceIte] <;>
  first
    | (rw [if_pos (by dur_arith)]; try trivial)
    | (rw [if_neg (by dur_arith)]; refine ⟨_, _, rfl, ?_, ?_⟩ <;> first | trivial | dur_arith)))

theorem int_part_spec (k : UnitK) (n : U64) :
    duration.int_part_adapted (unitCode k) n ⦃ r => IntPost k n.val r ⦄ := by
  have hn : n.val ≤ U64.max := by scalar_tac
  cases k <;> unfold duration.int_part_adapted <;> simp only [unitCode] <;>
    simp (config := {decide := true}) only [↓reduceIte]
  · rw [spec_ok]; simp (config := {decide := true}) only [IntPost, intFac, subSecond, scaleNs, NS, ↓reduceIte]
    rw [if_neg (by dur_arith)]; exact ⟨_, _, rfl, by simp, by simp⟩
  · int_case n 1000#u64
  · int_case n 1000000#u64
  · rw [spec_ok]; simp (config := {decide := true}) only [IntPost, intFac, subSecond, scaleNs, NS, ↓reduceIte]
    rw [if_neg (by dur_arith)]; exact ⟨_, _, rfl, by simp, by simp⟩
  · int_case n 60#u64
  · int_case n 3600#u64
  · int_case n 86400#u64
  · step as ⟨i, hi⟩
    obtain rfl : i = 604800#u64 := by apply UScalar.eq_imp; simp at hi ⊢; omega
    int_case n 604800#u64
  · int_case n 2630016#u64
  · int_case n 31557600#u64

def FracPost (k : UnitK) (num den : Nat) (r : core.result.Result (U64 × U64) duration.ErrorAdapted) : Prop :=
  if k = .ns then r = .Err .NumberOverflow
  else if num * fracFactor k > U64MAX then r = .Err .NumberOverflow
  else if (num * fracFactor k) % den ≠ 0 then r = .Err .NumberOverflow
  else ∃ a b : U64, r = .Ok (a, b) ∧
    a.val = (if wholeSecUnit k then num * fracFactor k / den else 0) ∧
    b.val = (if wholeSecUnit k then 0 else num * fracFactor k / den)

macro "frac_case " a:term:max b:term:max d:term:max hd:term:max : tactic => `(tactic| (
  rcases mul_adapted_cases $a $b with ⟨hov, heq⟩ | ⟨z, hz, hle, heq⟩ <;> rw [heq] <;>
  simp only [Std.bind_ok, bind_tc_ok, branch_ok, branch_err, from_residual_err]
  · rw [spec_ok]
    simp (config := {decide := true}) only [FracPost, fracFactor, wholeSecUnit, scaleNs, NS, ↓reduceIte]
    rw [if_pos (by dur_arith)]; try trivial
  · simp only [UScalar.ofNatCore_val_eq] at hz
    rcases div_adapted_cases z $d $hd with ⟨hnd, heq2⟩ | ⟨q, hq, hmod, heq2⟩ <;> rw [heq2] <;>
      simp only [Std.bind_ok, bind_tc_ok, branch_ok, branch_err, from_residual_err] <;> rw [spec_ok] <;>
      simp (config := {decide := true}) only [FracPost, fracFactor, wholeSecUnit, scaleNs, NS, ↓reduceIte]
    · rw [if_neg (by dur_arith), if_pos (by rw [← hz]; exact hnd)]; try trivial
    · rw [if_neg (by dur_arith), if_neg (by rw [← hz]; simpa using hmod)]
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> simp [hq, hz]))

theorem frac_part_spec (k : UnitK) (num den : U64) (hd : 0 < den.val) :
    duration.frac_part_adapted (unitCode k) num den ⦃ r => FracPost k num.val den.val r ⦄ := by
  have hn : num.val ≤ U64.max := by scalar_tac
  cases k <;> unfold duration.frac_part_adapted <;> simp only [unitCode] <;>
    simp (config := {decide := true}) only [↓reduceIte]
  · rw [spec_ok]; simp [FracPost]
  · frac_case num 1000#u64 den hd
  · frac_case num 1000000#u64 den hd
  · frac_case num 1000000000#u64 den hd
  · frac_case num 60000000000#u64 den hd
  · frac_case num 3600#u64 den hd
  · frac_case num 86400#u64 den hd
  · step as ⟨i, hi⟩
    obtain rfl : i = 604800#u64 := by apply UScalar.eq_imp; simp at hi ⊢; omega
    frac_case num 604800#u64 den hd
  · frac_case num 2630016#u64 den hd
  · frac_case num 31557600#u64 den hd

/-! ### `evalSpan` in release mode, stage by stage -/

/-- The fraction stage of `evalSpan` (a verbatim copy, release mode). -/
def fracStage (u : UnitK) (acc1 : Nat) (frac : Option (List Nat)) : Option (Res DErr Nat) :=
        match frac with
        | none => some (.ok acc1)
        | some ds =>
          let k := ds.length
          let num := ds.foldl (fun a d => a * 10 + d) 0
          if RM.nsFracOverflow ∧ u = .ns then some (.err .numberOverflow)
          else if RM.fracMulLimit ∧ num * fracFactor u > U64MAX then some (.err .numberOverflow)
          else if RM.wholeSecFrac ∧ wholeSecUnit u ∧ (num * (scaleNs u / NS)) % 10 ^ k ≠ 0 then
            some (.err .numberOverflow)
          else if (num * scaleNs u) % 10 ^ k ≠ 0 then some (.err .numberOverflow)
          else
            let v := num * scaleNs u / 10 ^ k
            if wholeSecUnit u then addPart RM acc1 (v / NS) (v % NS) else addPart RM acc1 0 v

theorem evalSpan_unknown (acc n st en : Nat) (ds : Option (List Nat)) (w bs : List Nat)
    (hl : lookupUnit w = none) :
    evalSpan RM acc ⟨n, ds, st, en, w⟩ bs =
      some (.err (.unknownUnit st en ((bs.drop st).take (en - st)) n)) := by
  simp [evalSpan, hl]

theorem intFac_scale (k : UnitK) (n : Nat) :
    (if subSecond k then 0 else n * scaleNs k / NS) = (if subSecond k then 0 else n * intFac k) ∧
    (if subSecond k then n * scaleNs k else 0) = (if subSecond k then n * intFac k else 0) := by
  cases k <;> simp (config := {decide := true}) [subSecond, scaleNs, intFac, NS] <;> try omega

theorem evalSpan_int (acc n st en : Nat) (ds : Option (List Nat)) (w bs : List Nat) (k : UnitK)
    (hl : lookupUnit w = some k) (hnov : ¬ n * intFac k > U64MAX) :
    evalSpan RM acc ⟨n, ds, st, en, w⟩ bs =
      match addPart RM acc (if subSecond k then 0 else n * intFac k)
          (if subSecond k then n * intFac k else 0) with
      | none => none
      | some (.err e) => some (.err e)
      | some (.ok acc1) => fracStage k acc1 ds := by
  have hsub : ¬ (subSecond k = true ∧ n * scaleNs k > U64MAX) := by
    cases k <;> simp (config := {decide := true}) [subSecond, scaleNs, intFac, NS] at hnov ⊢ <;> omega
  simp only [evalSpan, hl, hsub, ↓reduceIte]
  rw [(intFac_scale k n).1, (intFac_scale k n).2]
  rfl

theorem evalSpan_intov (acc n st en : Nat) (ds : Option (List Nat)) (w bs : List Nat) (k : UnitK)
    (hl : lookupUnit w = some k) (hov : n * intFac k > U64MAX) :
    evalSpan RM acc ⟨n, ds, st, en, w⟩ bs = some (.err .numberOverflow) := by
  have hm : acc % NS < NS := Nat.mod_lt _ (by simp [NS])
  cases k <;> simp (config := {decide := true}) only [evalSpan, hl, subSecond, scaleNs, intFac, NS,
    ↓reduceIte, true_and, mul_one, false_and, Bool.false_eq_true] at hov ⊢
  all_goals first
    | (simp only [U64MAX] at hov ⊢; simp [hov]; done)
    | (rw [addPart_ovf (by dur_arith) (by dur_arith) (by dur_arith)])

theorem fracStage_ns (acc1 : Nat) (ds : List Nat) :
    fracStage .ns acc1 (some ds) = some (.err .numberOverflow) := by
  simp [fracStage, RM, releaseMode]

theorem fracStage_ff (k : UnitK) (acc1 : Nat) (ds : List Nat) (hk : k ≠ .ns)
    (h : digval ds * fracFactor k > U64MAX) :
    fracStage k acc1 (some ds) = some (.err .numberOverflow) := by
  simp only [fracStage, RM, releaseMode, hk, true_and, and_false, ↓reduceIte]
  rw [if_pos (by simpa [digval] using h)]

theorem fracStage_mod (k : UnitK) (acc1 : Nat) (ds : List Nat) (hk : k ≠ .ns)
    (h1 : ¬ digval ds * fracFactor k > U64MAX) (h2 : (digval ds * fracFactor k) % 10 ^ ds.length ≠ 0) :
    fracStage k acc1 (some ds) = some (.err .numberOverflow) := by
  simp only [fracStage, RM, releaseMode, hk, true_and, and_false, ↓reduceIte]
  rw [if_neg (by simpa [digval] using h1)]
  have hd : 0 < 10 ^ ds.length := by positivity
  cases k
  · exact absurd rfl hk
  all_goals simp (config := {decide := true}) only [wholeSecUnit, scaleNs, fracFactor, NS, ↓reduceIte,
    true_and, false_and] at h2 ⊢
  all_goals first
    | (rw [if_pos (by simpa [digval] using h2)])
    | (rw [if_pos (by simpa [digval] using h2)])

theorem foldl_digval (ds : List Nat) : ds.foldl (fun a d => a * 10 + d) 0 = digval ds := rfl

theorem fracStage_whole (k : UnitK) (c acc1 : Nat) (ds : List Nat) (hk : k ≠ .ns)
    (hsc : scaleNs k = c * NS) (hff : fracFactor k = c) (hw : wholeSecUnit k = true)
    (h1 : ¬ digval ds * fracFactor k > U64MAX) (h2 : (digval ds * fracFactor k) % 10 ^ ds.length = 0) :
    fracStage k acc1 (some ds) = addPart RM acc1 (digval ds * c / 10 ^ ds.length) 0 := by
  rw [hff] at h1 h2
  have hdvd : 10 ^ ds.length ∣ digval ds * c := Nat.dvd_of_mod_eq_zero h2
  have hNS : 0 < NS := by simp [NS]
  have e1 : digval ds * (c * NS) = digval ds * c * NS := by ring
  have hm2 : (digval ds * (c * NS)) % 10 ^ ds.length = 0 := by
    rw [e1]; exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hdvd _)
  have hv : digval ds * (c * NS) / 10 ^ ds.length = digval ds * c / 10 ^ ds.length * NS := by
    rw [e1, Nat.mul_div_right_comm hdvd]
  have hsd : c * NS / NS = c := Nat.mul_div_cancel c hNS
  simp only [fracStage, RM, releaseMode, hk, true_and, and_false, ↓reduceIte, foldl_digval, hff, hsc,
    hw, hsd, h2, hm2, ne_eq, not_true_eq_false, hv]
  rw [if_neg (by simpa using h1)]
  simp [Nat.mul_div_cancel _ hNS, Nat.mul_mod_left]

theorem fracStage_part (k : UnitK) (acc1 : Nat) (ds : List Nat) (hk : k ≠ .ns)
    (hsc : scaleNs k = fracFactor k) (hw : wholeSecUnit k = false)
    (h1 : ¬ digval ds * fracFactor k > U64MAX) (h2 : (digval ds * fracFactor k) % 10 ^ ds.length = 0) :
    fracStage k acc1 (some ds) = addPart RM acc1 0 (digval ds * fracFactor k / 10 ^ ds.length) := by
  simp only [fracStage, RM, releaseMode, hk, true_and, and_false, ↓reduceIte, foldl_digval, hsc,
    hw, h2, ne_eq, not_true_eq_false, Bool.false_eq_true, false_and]
  rw [if_neg (by simpa using h1)]

theorem fracStage_ok (k : UnitK) (acc1 : Nat) (ds : List Nat) (hk : k ≠ .ns)
    (h1 : ¬ digval ds * fracFactor k > U64MAX) (h2 : (digval ds * fracFactor k) % 10 ^ ds.length = 0) :
    fracStage k acc1 (some ds) =
      addPart RM acc1 (if wholeSecUnit k then digval ds * fracFactor k / 10 ^ ds.length else 0)
        (if wholeSecUnit k then 0 else digval ds * fracFactor k / 10 ^ ds.length) := by
  cases k
  · exact absurd rfl hk
  all_goals first
    | (rw [fracStage_part _ _ _ hk rfl (by decide) h1 h2]; simp (config := {decide := true}) [wholeSecUnit])
    | (rw [fracStage_whole _ _ _ _ hk rfl rfl (by decide) h1 h2]; simp (config := {decide := true}) [wholeSecUnit, fracFactor])

/-! ### `parse_unit_adapted` -/

theorem word_take (s : Slice U8) (st en : Nat) (w : List Nat) (hse : st ≤ en) (hen : en ≤ s.length)
    (hb : (bytes s).drop st = encW w ++ (bytes s).drop en) :
    ((bytes s).drop st).take (en - st) = encW w := by
  have hl := congrArg List.length hb
  simp only [List.length_drop, List.length_append, bytes_length] at hl
  rw [hb, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem parse_unit_out (s : Slice U8) (n : U64) (frac : Option duration.FractionAdapted)
    (start en : Usize) (out : duration.DurationAdapted) (acc : Nat) (w : List Nat)
    (ds : Option (List Nat)) (hout : OutRel out acc) (hfr : FracRel frac ds)
    (hse : start.val ≤ en.val) (hen : en.val ≤ s.length)
    (hb : (bytes s).drop start.val = encW w ++ (bytes s).drop en.val) (hw : UnitChars w) :
    Out (duration.parse_unit_adapted s n frac start en out)
      (fun r => ∃ v, evalSpan RM acc ⟨n.val, ds, start.val, en.val, w⟩ (bytes s) = some v ∧ RelD r v)
      (evalSpan RM acc ⟨n.val, ds, start.val, en.val, w⟩ (bytes s) = none) := by
  unfold duration.parse_unit_adapted
  have hc1 : start ≤ en := by scalar_tac
  have hc2 : en.val ≤ s.length := hen
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index, hc1, hc2, and_self, ↓reduceIte, Std.bind_ok]
  generalize hsl : Slice.from (s.val.slice start.val en.val) _ = sl
  have hslb : bytes sl = ((bytes s).drop start.val).take (en.val - start.val) := by
    rw [← hsl]; simp [bytes, List.slice, List.map_take, List.map_drop]
  have hwb : bytes sl = encW w := by rw [hslb]; exact word_take s _ _ w hse hen hb
  rw [unit_from_bytes_word sl w hwb hw, Std.bind_ok]
  cases hl : lookupUnit w with
  | none =>
    simp only [Option.map_none]
    obtain ⟨v, hveq, hvp⟩ := ok_of_spec
      (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 sl (by intro x _; rfl))
    rw [hveq, Std.bind_ok]
    apply Out_ok
    refine ⟨_, evalSpan_unknown _ _ _ _ _ _ _ hl, ?_⟩
    simp only [RelD, absErr]
    rw [← hslb]
    simp [bytes, alloc.vec.Vec.val, ← hvp]
  | some k =>
    simp only [Option.map_some]
    apply Out_bind (Out_of_spec (int_part_spec k n)); intro r hr
    by_cases hov : n.val * intFac k > U64MAX
    · rw [IntPost, if_pos hov] at hr; subst hr
      simp only [branch_err, Std.bind_ok, from_residual_err]
      exact Out_ok ⟨_, evalSpan_intov _ _ _ _ _ _ _ _ hl hov, rfl⟩
    · rw [IntPost, if_neg hov] at hr
      obtain ⟨a, b, rfl, ha, hb'⟩ := hr
      simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
      rw [evalSpan_int _ _ _ _ _ _ _ _ hl hov, ← ha, ← hb']
      apply Out_bind' (add_current_out a b out acc hout) (fun hF => by rw [hF])
      intro r1 ⟨v1, hv1, hrel1⟩
      rw [hv1]
      cases r1 with
      | Err e =>
        simp only [RelD] at hrel1; subst hrel1
        simp only [branch_err, Std.bind_ok, from_residual_err]
        exact Out_ok ⟨_, rfl, rfl⟩
      | Ok d =>
        obtain ⟨hdn, rfl⟩ := hrel1
        simp only [branch_ok, Std.bind_ok]
        match frac, ds, hfr with
        | none, none, _ =>
          exact Out_ok ⟨_, rfl, hdn, rfl⟩
        | some f, some ds, hfok =>
          obtain ⟨hnum, hden, hl1, hl19, hdig⟩ := hfok
          have hdpos : 0 < f.denominator.val := by rw [hden]; positivity
          simp only
          apply Out_bind (Out_of_spec (frac_part_spec k f.numerator f.denominator hdpos)); intro r2 hr2
          simp only [FracPost, hnum, hden] at hr2
          by_cases hns : k = .ns
          · subst hns; simp only [↓reduceIte] at hr2; subst hr2
            simp only [branch_err, Std.bind_ok, from_residual_err]
            exact Out_ok ⟨_, fracStage_ns _ _, rfl⟩
          simp only [hns, ↓reduceIte] at hr2
          by_cases hff : digval ds * fracFactor k > U64MAX
          · simp only [hff, ↓reduceIte] at hr2; subst hr2
            simp only [branch_err, Std.bind_ok, from_residual_err]
            exact Out_ok ⟨_, fracStage_ff _ _ _ hns hff, rfl⟩
          simp only [hff, ↓reduceIte] at hr2
          by_cases hmod : (digval ds * fracFactor k) % 10 ^ ds.length ≠ 0
          · have hmod' := hmod
            simp only [ne_eq] at hmod'
            simp only [hmod', ↓reduceIte, ne_eq, not_false_eq_true, ite_not] at hr2; subst hr2
            simp only [branch_err, Std.bind_ok, from_residual_err]
            exact Out_ok ⟨_, fracStage_mod _ _ _ hns hff hmod, rfl⟩
          have hmod' : (digval ds * fracFactor k) % 10 ^ ds.length = 0 := by simpa using hmod
          simp only [hmod', ↓reduceIte, ne_eq, not_true_eq_false, ite_not] at hr2
          obtain ⟨a2, b2, rfl, ha2, hb2⟩ := hr2
          simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
          rw [fracStage_ok _ _ _ hns hff (by simpa using hmod), ← ha2, ← hb2]
          exact add_current_out a2 b2 d _ ⟨hdn, rfl⟩

end HumantimeProofs
