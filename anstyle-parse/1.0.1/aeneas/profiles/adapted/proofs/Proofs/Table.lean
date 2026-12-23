import Specs

/-!
# State table: `state_change` (adapted copy) against `specTransition`

Implementation lemmas reduce the generated `state.state_change_adapted` to a lookup in the
generated `STATE_CHANGES` table followed by `state.definitions.STATES`/`state.definitions.ACTIONS` decoding; a kernel-checked
enumeration then compares every one of the 16 × 256 entries with the independent
`specTransition` written from the `generate_state_changes!` input.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec

namespace AnstyleParseAdaptedProofs


def entry (i : Nat) (b : Nat) : U8 :=
  (state.table.STATE_CHANGES.val.getD i (Array.repeat 256#usize 0#u8)).val.getD b 0#u8

def idx (s : State) : Nat := (read_discriminant s : U8).val

private theorem cast_usize_val {t : UScalarTy} (x : UScalar t) (h : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)

theorem lookup_eq (s : State) (b : U8) :
    state.state_change_lookup_adapted s b = ok (entry (idx s) b.val) := by
  have hs : idx s < 16 := by cases s <;> decide
  have hb : b.val < 256 := b.hBounds
  have hlen : state.table.STATE_CHANGES.val.length = 16 := by simp
  unfold state.state_change_lookup_adapted
  simp only [lift, Array.index_usize, Array.getElem?_Usize_eq, bind_ok]
  have h1 := cast_usize_val (read_discriminant s) (by simp [idx] at hs; scalar_tac)
  have h2 := cast_usize_val b (by scalar_tac)
  simp only [h1, h2]
  simp only [idx] at hs
  have hrow : ∀ i (h : i < 16), (state.table.STATE_CHANGES.val[i]'(by simp; omega)).val.length = 256 := by simp
  simp only [entry, idx, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [bind_ok, Option.getD_some]
  rw [List.getElem?_eq_getElem (by rw [hrow _ hs]; omega)]
  simp


def decode (d : U8) : State × Action :=
  (state.definitions.STATES.val.getD (d.val % 16) state.definitions.State.Anywhere, state.definitions.ACTIONS.val.getD (d.val / 16) state.definitions.Action.Nop)

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

theorem and15 (d : U8) : (d &&& 15#u8).val = d.val % 16 := by
  simp only [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod d.val 4

theorem shr4 (d : U8) : ∃ r, (d >>> 4#i32 : Result U8) = ok r ∧ r.val = d.val / 16 := by
  obtain ⟨r, hr, hv, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec d 4#i32 (by decide) (by decide))
  exact ⟨r, hr, by rw [hv, Nat.shiftRight_eq_div_pow]; rfl⟩

theorem unpack_eq (d : U8) : state.definitions.unpack_adapted d = ok (decode d) := by
  obtain ⟨r, hr, hv⟩ := shr4 d
  have hd : d.val < 256 := d.hBounds
  unfold state.definitions.unpack_adapted
  simp only [lift, bind_ok, hr, Array.index_usize, Array.getElem?_Usize_eq]
  have h1 := U8.cast_Usize_val_eq (d &&& 15#u8)
  have h2 := U8.cast_Usize_val_eq r
  simp only [h1, h2, and15, hv, decode, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
  simp


def changeByte (s : State) (b : Nat) : U8 :=
  if entry 0 b = 0#u8 then entry (idx s) b else entry 0 b

theorem state_change_eq (s : State) (b : U8) :
    state.state_change_adapted s b = ok (decode (changeByte s b.val)) := by
  unfold state.state_change_adapted
  have h0 : idx state.definitions.State.Anywhere = 0 := by decide
  simp only [lookup_eq, h0, bind_ok, changeByte]
  split <;> simp [unpack_eq]


/-- All sixteen states, in discriminant order. -/
def allStates : List State :=
  [.Anywhere, .CsiEntry, .CsiIgnore, .CsiIntermediate, .CsiParam, .DcsEntry, .DcsIgnore,
   .DcsIntermediate, .DcsParam, .DcsPassthrough, .Escape, .EscapeIntermediate, .Ground,
   .OscString, .SosPmApcString, .Utf8]

theorem mem_allStates (s : State) : s ∈ allStates := by cases s <;> decide

/-- Kernel-evaluated comparison of the whole generated table with `specTransition`. -/
def tableAgrees : Bool :=
  allStates.all fun s => (List.range 256).all fun n =>
    decide (decode (changeByte s n) = specTransition s n)

theorem tableAgrees_true : tableAgrees = true := by decide +kernel

theorem decode_changeByte (s : State) (n : Nat) (hn : n < 256) :
    decode (changeByte s n) = specTransition s n := by
  have h := tableAgrees_true
  simp only [tableAgrees, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h s (mem_allStates s) n hn

theorem stateChange : StateChange_spec := by
  intro s b
  rw [state_change_eq, decode_changeByte s b.val b.hBounds]

/-- Discriminant decoding used by `TryFrom<u8>`: `state.definitions.STATES`/`state.definitions.ACTIONS` follow the documented
order. -/
theorem states_getD (n : Nat) (h : n < 16) : stateOfNat n = some (state.definitions.STATES.val.getD n state.definitions.State.Anywhere) := by
  have : ∀ n < 16, stateOfNat n = some (state.definitions.STATES.val.getD n state.definitions.State.Anywhere) := by decide +kernel
  exact this n h

theorem actions_getD (n : Nat) (h : n < 16) : actionOfNat n = some (state.definitions.ACTIONS.val.getD n state.definitions.Action.Nop) := by
  have : ∀ n < 16, actionOfNat n = some (state.definitions.ACTIONS.val.getD n state.definitions.Action.Nop) := by decide +kernel
  exact this n h

end AnstyleParseAdaptedProofs
