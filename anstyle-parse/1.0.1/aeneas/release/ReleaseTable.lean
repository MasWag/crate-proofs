import Frozen

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace ReleaseProofs

def entry (i : Nat) (b : Nat) : U8 :=
  (state.table.STATE_CHANGES.val.getD i (Array.repeat 256#usize 0#u8)).val.getD b 0#u8

def idx (s : State) : Nat := (read_discriminant s : U8).val

private theorem cast_usize_val {t : UScalarTy} (x : UScalar t) (h : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)

theorem lookup_eq (s : State) (b : U8) :
    state.state_change_ s b = ok (entry (idx s) b.val) := by
  have hs : idx s < 16 := by cases s <;> decide
  have hb : b.val < 256 := b.hBounds
  have hlen : state.table.STATE_CHANGES.val.length = 16 := by simp
  unfold state.state_change_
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

def decode (d : U8) : State × Action :=
  ((stateOfNat (d.val % 16)).getD .Anywhere, (actionOfNat (d.val / 16)).getD .Nop)

theorem state_cast (x : U8) (h : x.val < 16) :
    core.intrinsics.transmute State x = ok ((stateOfNat x.val).getD .Anywhere) := by
  have he : ∀ n < 16, (ByteEnum.Tags.values (α := State)).find?
      (fun y => decide ((ByteEnum.Tags.tag y).val = n)) =
      some ((stateOfNat n).getD .Anywhere) := by decide +kernel
  unfold core.intrinsics.transmute
  simp only [UScalar.eq_equiv, he x.val h]

theorem action_cast (x : U8) (h : x.val < 16) :
    core.intrinsics.transmute Action x = ok ((actionOfNat x.val).getD .Nop) := by
  have he : ∀ n < 16, (ByteEnum.Tags.values (α := Action)).find?
      (fun y => decide ((ByteEnum.Tags.tag y).val = n)) =
      some ((actionOfNat n).getD .Nop) := by decide +kernel
  unfold core.intrinsics.transmute
  simp only [UScalar.eq_equiv, he x.val h]

theorem unpack_eq (d : U8) : state.definitions.unpack d = ok (decode d) := by
  obtain ⟨r,hr,hv⟩ := shr4 d
  have hd : d.val < 256 := d.hBounds
  have hl : (d &&& 15#u8).val < 16 := by rw [and15]; omega
  have hu : r.val < 16 := by omega
  unfold state.definitions.unpack
  simp only [lift, bind_ok, hr, state_cast _ hl, action_cast _ hu, and15, hv, decode]

theorem nibble_tags (d : U8) :
    (read_discriminant (decode d).1 : U8).val = d.val % 16 ∧
    (read_discriminant (decode d).2 : U8).val = d.val / 16 := by
  have h : ∀ n < 16, (read_discriminant ((stateOfNat n).getD .Anywhere) : U8).val = n ∧
      (read_discriminant ((actionOfNat n).getD .Nop) : U8).val = n := by decide +kernel
  have hd : d.val < 256 := d.hBounds
  exact ⟨(h _ (Nat.mod_lt _ (by decide : 0 < 16))).1, (h _ (by omega)).2⟩

def changeByte (s : State) (b : Nat) : U8 :=
  if entry 0 b = 0#u8 then entry (idx s) b else entry 0 b

theorem state_change_eq (s : State) (b : U8) :
    state.state_change s b = ok (decode (changeByte s b.val)) := by
  unfold state.state_change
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

end ReleaseProofs
