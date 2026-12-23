import Proofs.DurationLoop
import Proofs.DurationSound

/-! Duration parser: public contracts D2–D6 and refutations of D1 on the
specification's witnesses (NOTES H1, H2). All statements are about the adapted
generated function `duration.parse_duration_adapted`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

/-- **D6.** `Duration::from_str` is `parse_duration` (adapted bodies). -/
theorem duration_from_str_eq (s : Slice U8) :
    duration.duration_from_str_adapted s = duration.parse_duration_adapted s := rfl

/-! ### Result conventions

`RelD r v` relates a release result to a model result: `Ok d` stands for
`d.secs * 10^9 + d.nanos` nanoseconds with `d.nanos < 10^9`, and an error stands for
its field-by-field image `absErr` (offsets as naturals, the `UnknownUnit` unit as its
byte list). The relation is functional in both directions: -/

theorem RelD_ok_iff (d : duration.DurationAdapted) (x : Nat) :
    RelD (.Ok d) (.ok x) ↔ d.secs.val = x / NS ∧ d.nanos.val = x % NS := by
  simp only [RelD, Res.ok.injEq]
  constructor
  · rintro ⟨h1, rfl⟩; simp [NS] at h1 ⊢; omega
  · rintro ⟨h1, h2⟩; refine ⟨by rw [h2]; exact Nat.mod_lt _ (by simp [NS]), ?_⟩
    rw [h1, h2]; simp [NS]; omega

theorem RelD_err_iff (e : duration.ErrorAdapted) (e' : DErr) :
    RelD (.Err e) (.err e') ↔ absErr e = e' := by
  simp only [RelD, Res.err.injEq]; exact eq_comm

theorem RelD_ok_err (d : duration.DurationAdapted) (e : DErr) : ¬ RelD (.Ok d) (.err e) := by
  simp [RelD]

theorem RelD_err_ok (e : duration.ErrorAdapted) (x : Nat) : ¬ RelD (.Err e) (.ok x) := by
  simp [RelD]

theorem RelD_unique {r : core.result.Result duration.DurationAdapted duration.ErrorAdapted}
    {v w : Res DErr Nat} (h1 : RelD r v) (h2 : RelD r w) : v = w := by
  cases r with
  | Ok d => exact h1.2.trans h2.2.symm
  | Err e => exact h1.trans h2.symm

/-! ### D5 (behaviour record) -/

/-- **D5, returning case.** On valid UTF-8, if the observed model gives `v`, the
adapted parser returns a result representing `v`. -/
theorem parse_duration_obs_some (s : Slice U8) (hv : ValidUtf8 (bytes s)) (v : Res DErr Nat)
    (h : durationObs (bytes s) = some v) :
    ∃ r, duration.parse_duration_adapted s = .ok r ∧ RelD r v := by
  rcases parse_duration_out s hv with ⟨r, hr, v', hv', hrel⟩ | ⟨-, hF⟩
  · rw [h] at hv'; cases hv'; exact ⟨r, hr, hrel⟩
  · rw [h] at hF; cases hF

/-- **D5, panicking case.** On valid UTF-8, if the observed model gives `none`, the
adapted parser panics. -/
theorem parse_duration_obs_none (s : Slice U8) (hv : ValidUtf8 (bytes s))
    (h : durationObs (bytes s) = none) :
    duration.parse_duration_adapted s = .fail .panic := by
  rcases parse_duration_out s hv with ⟨r, hr, v', hv', hrel⟩ | ⟨hm, -⟩
  · rw [h] at hv'; cases hv'
  · exact hm

/-! ### Witness slices -/

/-- A byte slice with the given byte values (each below 256). -/
def mkSlice (l : List Nat) (h : l.length ≤ Usize.max) : Slice U8 :=
  Slice.from (l.map (fun n => (⟨BitVec.ofNat 8 n⟩ : U8))) (by simpa using h)

theorem map_val_ofNat (l : List Nat) (hb : ∀ x ∈ l, x < 256) :
    (l.map (fun n => (⟨BitVec.ofNat 8 n⟩ : U8))).map (fun x => x.val) = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih (fun y hy => hb y (by simp [hy]))⟩
    have hx := hb x (by simp)
    show (BitVec.ofNat 8 x).toNat = x
    rw [BitVec.toNat_ofNat]; omega

theorem bytes_mkSlice (l : List Nat) (h : l.length ≤ Usize.max) (hb : ∀ x ∈ l, x < 256) :
    bytes (mkSlice l h) = l := by
  unfold bytes mkSlice
  rw [Slice.from_val]
  exact map_val_ofNat l hb

/-- NOTES H1: `"18446744073709551615s 1000ms"`. -/
def wH1 : List Nat := [49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53, 115, 32, 49, 48, 48, 48, 109, 115]

theorem wH1_eq : wH1 = bs "18446744073709551615s 1000ms" := by decide +kernel

def sH1 : Slice U8 := mkSlice wH1 (by simp [wH1]; scalar_tac)

theorem bytes_sH1 : bytes sH1 = wH1 := bytes_mkSlice _ _ (by decide)

theorem valid_wH1 : ValidUtf8 wH1 := by unfold ValidUtf8; decide

theorem obs_wH1 : durationObs wH1 = none := by decide

theorem doc_wH1 : durationDoc wH1 = some (.err .numberOverflow) := by decide

/-- **D2 refuted.** On the valid UTF-8 input `"18446744073709551615s 1000ms"` the
adapted parser panics (`duration_new_adapted(u64::MAX, 1_000_000_000)`). -/
theorem d2_refuted_H1 : duration.parse_duration_adapted sH1 = .fail .panic :=
  parse_duration_obs_none sH1 (by rw [bytes_sH1]; exact valid_wH1) (by rw [bytes_sH1]; exact obs_wH1)

theorem d2_false : ¬ ∀ s : Slice U8, ValidUtf8 (bytes s) → duration.parse_duration_adapted s ≠ .fail .panic :=
  fun h => h sH1 (by rw [bytes_sH1]; exact valid_wH1) d2_refuted_H1

/-- **D1 refuted on H1**: the documented result is `NumberOverflow`, the adapted
parser panics. -/
theorem d1_refuted_H1 :
    durationDoc (bytes sH1) = some (.err .numberOverflow) ∧
      ¬ ∃ r, duration.parse_duration_adapted sH1 = .ok r := by
  refine ⟨by rw [bytes_sH1]; exact doc_wH1, ?_⟩
  rintro ⟨r, hr⟩
  rw [d2_refuted_H1] at hr
  have := congrArg Result.match hr
  simp at this

/-- NOTES H2: `"1 2s"` (whitespace inside a number). -/
def wH2 : List Nat := [49, 32, 50, 115]

theorem wH2_eq : wH2 = bs "1 2s" := by decide +kernel

def sH2 : Slice U8 := mkSlice wH2 (by simp [wH2]; scalar_tac)

theorem bytes_sH2 : bytes sH2 = wH2 := bytes_mkSlice _ _ (by decide)

/-- **D1 refuted on H2**: the adapted parser returns 12 s while the documented
result is `UnknownUnit {start: 2, end: 2, unit: "", value: 1}`. -/
theorem d1_refuted_H2 :
    durationDoc (bytes sH2) = some (.err (.unknownUnit 2 2 [] 1)) ∧
      ∃ r, duration.parse_duration_adapted sH2 = .ok r ∧ RelD r (.ok (12 * NS)) ∧
        ¬ RelD r (.err (.unknownUnit 2 2 [] 1)) := by
  have hv : ValidUtf8 (bytes sH2) := by rw [bytes_sH2]; unfold ValidUtf8; decide
  have ho : durationObs (bytes sH2) = some (.ok (12 * NS)) := by rw [bytes_sH2]; decide
  refine ⟨by rw [bytes_sH2]; decide, ?_⟩
  obtain ⟨r, hr, hrel⟩ := parse_duration_obs_some sH2 hv _ ho
  exact ⟨r, hr, hrel, fun h => by have := RelD_unique hrel h; cases this⟩

/-! ### Counterexample to the model obligation `obs_panic_doc`

`obs_panic_doc` (spec-draft/obligations.json) has no `¬ WsInNumber` premise. With
whitespace inside the first number, the release absorbs it (R1) and panics (R8),
while the documented model stops at the whitespace with `UnknownUnit`. -/

/-- `"1 8446744073709551615s 1000ms"`. -/
def wPanicWs : List Nat :=
  [49, 32, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53, 115, 32,
   49, 48, 48, 48, 109, 115]

theorem wPanicWs_eq : wPanicWs = bs "1 8446744073709551615s 1000ms" := by decide +kernel

theorem obs_panic_doc_false :
    ValidUtf8 wPanicWs ∧ durationObs wPanicWs = none ∧
      durationDoc wPanicWs = some (.err (.unknownUnit 2 2 [] 1)) ∧ WsInNumber wPanicWs := by
  refine ⟨by unfold ValidUtf8; decide, by decide, by decide, by unfold WsInNumber; decide⟩

theorem obs_panic_doc_refuted :
    ¬ ∀ s : List Nat, ValidUtf8 s → durationObs s = none → durationDoc s = some (.err .numberOverflow) := by
  intro h
  obtain ⟨hv, ho, hd, -⟩ := obs_panic_doc_false
  have := h _ hv ho
  rw [hd] at this; cases this

/-- The adapted parser itself panics on this input (by D5). -/
def sPanicWs : Slice U8 := mkSlice wPanicWs (by simp [wPanicWs]; scalar_tac)

theorem parse_duration_panics_ws : duration.parse_duration_adapted sPanicWs = .fail .panic := by
  have hb : bytes sPanicWs = wPanicWs := bytes_mkSlice _ _ (by decide)
  exact parse_duration_obs_none _ (by rw [hb]; exact obs_panic_doc_false.1)
    (by rw [hb]; exact obs_panic_doc_false.2.1)

/-! ### D3 (soundness) -/

theorem result_ok_inj {α : Type} {a b : α} (h : (Result.ok a : Result α) = .ok b) : a = b := by
  have := congrArg Result.match h; simpa using this

theorem result_ok_ne_fail {α : Type} {a : α} {e : Error} : (Result.ok a : Result α) ≠ .fail e := by
  intro h; have := congrArg Result.match h; simp at this

theorem absErr_ne_overflow (e : duration.ErrorAdapted) (h : e ≠ .NumberOverflow) :
    absErr e ≠ .numberOverflow := by
  cases e <;> simp_all [absErr]

/-- **D3 (soundness).** For valid UTF-8 without whitespace inside numbers: every
returned duration is the documented value; every error other than `NumberOverflow`
is the documented one (with the release's `NumberExpected` offset convention,
`docModeNE`); a failure (panic) happens only where the documented result is
`NumberOverflow`. -/
theorem parse_duration_sound (s : Slice U8) (hv : ValidUtf8 (bytes s)) (hw : ¬ WsInNumber (bytes s)) :
    (∀ d, duration.parse_duration_adapted s = .ok (.Ok d) →
      durationDoc (bytes s) = some (.ok (d.secs.val * NS + d.nanos.val))) ∧
    (∀ e, duration.parse_duration_adapted s = .ok (.Err e) → e ≠ .NumberOverflow →
      durationModel docModeNE (bytes s) = some (.err (absErr e))) ∧
    (∀ err, duration.parse_duration_adapted s = .fail err →
      durationDoc (bytes s) = some (.err .numberOverflow)) := by
  rcases parse_duration_out s hv with ⟨r, hr, v, hobs, hrel⟩ | ⟨hm, hF⟩
  · refine ⟨fun d hd => ?_, fun e he hne => ?_, fun err hf => ?_⟩
    · rw [hr] at hd; have := result_ok_inj hd; subst this
      obtain ⟨-, rfl⟩ := hrel
      exact obs_ok_sound _ _ hv hw hobs
    · rw [hr] at he; have := result_ok_inj he; subst this
      simp only [RelD] at hrel; subst hrel
      exact obs_err_sound _ _ hv hw hobs (absErr_ne_overflow e hne)
    · rw [hr] at hf; exact absurd hf result_ok_ne_fail
  · refine ⟨fun d hd => ?_, fun e he hne => ?_, fun err _ => obs_panic_doc_ws _ hv hw hF⟩
    · rw [hm] at hd; exact absurd hd.symm result_ok_ne_fail
    · rw [hm] at he; exact absurd he.symm result_ok_ne_fail

/-- D4. On simple inputs without whitespace inside numbers, every documented
success is returned by the adapted parser with exactly the specified duration. -/
theorem parse_duration_complete_simple (s : Slice U8) (v : Nat)
    (hu : ValidUtf8 (bytes s)) (hw : ¬ WsInNumber (bytes s))
    (hs : SimpleSpans (bytes s)) (hd : durationDoc (bytes s) = some (.ok v)) :
    ∃ d : duration.DurationAdapted, duration.parse_duration_adapted s = .ok (.Ok d) ∧
      d.secs.val = v / NS ∧ d.nanos.val = v % NS := by
  obtain ⟨r, hr, hrel⟩ := parse_duration_obs_some s hu (.ok v)
    (obs_complete_simple _ v hu hw hs hd)
  cases r with
  | Ok d => exact ⟨d, hr, (RelD_ok_iff d v).mp hrel⟩
  | Err e => exact False.elim (RelD_err_ok e v hrel)

end HumantimeProofs
