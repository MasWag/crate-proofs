import Proofs.Digit

open Aeneas Aeneas.Std const_oid

namespace OidProof

theorem base128_len_spec (arc : U32) :
    ∃ width : Usize, encoder.base128_len arc = .ok width ∧
      OidSpec.Width arc.val width.val ∧ width.val ≤ 5 := by
  unfold encoder.base128_len
  simp only [UScalar.le_equiv, UScalar.ofNatCore_val_eq]
  have bound := arc.hBounds
  change arc.val < 4294967296 at bound
  repeat' split
  all_goals
    refine ⟨_, rfl, ?_, ?_⟩ <;>
      simp only [OidSpec.Width, UScalar.ofNatCore_val_eq] <;>
      norm_num at * <;> omega

private theorem checked_add_some (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c, Usize.checked_add a b = some c ∧ c.val = a.val + b.val := by
  have hs := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b <;> simp_all <;> omega


private def Written {capacity : Usize} (before after : Array U8 capacity)
    (arc start pos width : Nat) : Prop :=
  ∀ j : Nat, j < capacity.val →
    (after[j]!).val = if start ≤ j ∧ j < start + (width - pos)
      then OidSpec.octet arc (pos + (j - start)) width
      else (before[j]!).val

private theorem write_base128_spec {capacity : Usize}
    (state : encoder.Encoder capacity) (arc : U32) (pos width : Usize)
    (hpos : pos.val ≤ width.val) (hwidth : width.val ≤ 5)
    (hfit : state.cursor.val + (width.val - pos.val) ≤ capacity.val) :
    ∃ out, encoder.Encoder.write_base128 state arc pos width = .ok (.Ok out) ∧
      out.state = state.state ∧ out.cursor.val = state.cursor.val + (width.val - pos.val) ∧
      Written state.bytes out.bytes arc.val state.cursor.val pos.val width.val := by
  rw [encoder.Encoder.write_base128]
  by_cases hdone : width ≤ pos
  · have heq : width.val = pos.val := by scalar_tac
    refine ⟨state, by simp [hdone], rfl, by simp [heq], ?_⟩
    intro j hj
    simp [heq]
  · have hlt : pos.val < width.val := by scalar_tac
    have hindex : state.cursor.val < state.bytes.length := by
      change state.cursor.val < state.bytes.val.length
      rw [Array.length_eq]
      omega
    obtain ⟨byte, hbyte, hbyteVal⟩ := base128_byte_spec arc pos width hlt hwidth
    obtain ⟨cursor', hcursor', hcursorVal⟩ :=
      checked_add_some state.cursor 1#usize (by scalar_tac)
    obtain ⟨pos', hpos', hposVal⟩ := checked_add_some pos 1#usize (by scalar_tac)
    have hc : cursor'.val = state.cursor.val + 1 := by simpa using hcursorVal
    have hp : pos'.val = pos.val + 1 := by simpa using hposVal
    let next := { state with bytes := state.bytes.set state.cursor byte, cursor := cursor' }
    obtain ⟨out, hout, hstate, hfinish, hwritten⟩ :=
      write_base128_spec next arc pos' width (by omega) hwidth (by
        change cursor'.val + (width.val - pos'.val) ≤ capacity.val
        omega)
    refine ⟨out, ?_, hstate, ?_, ?_⟩
    · have harray : state.bytes.index_mut_usize state.cursor =
          .ok (state.bytes[state.cursor], state.bytes.set state.cursor) := by
        simp [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem (show state.cursor.val < state.bytes.val.length from hindex)]
      simpa [hdone, hbyte, harray, lift, hcursor', hpos', next] using hout
    · change out.cursor.val = cursor'.val + (width.val - pos'.val) at hfinish
      omega
    · intro j hj
      specialize hwritten j hj
      change (out.bytes[j]!).val = _ at hwritten ⊢
      by_cases hsame : j = state.cursor.val
      · subst j
        have he : (state.bytes.set state.cursor byte)[state.cursor.val]! = byte :=
          Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, hindex⟩
        simpa [next, hc, hp, OidProof.Written, he, hbyteVal, show 0 < width.val - pos.val by omega] using hwritten
      · have he : (state.bytes.set state.cursor byte)[j]! = state.bytes[j]! :=
          Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hsame)
        have hinterval : (cursor'.val ≤ j ∧ j < cursor'.val + (width.val - pos'.val)) ↔
            (state.cursor.val ≤ j ∧ j < state.cursor.val + (width.val - pos.val)) := by omega
        by_cases hj' : state.cursor.val ≤ j ∧ j < state.cursor.val + (width.val - pos.val)
        · have hposition : pos'.val + (j - cursor'.val) = pos.val + (j - state.cursor.val) := by omega
          simpa [Written, next, hinterval.mpr hj', hj', hposition] using hwritten
        · simpa [Written, next, mt hinterval.mp hj', hj', he] using hwritten
termination_by width.val - pos.val
decreasing_by omega


private theorem push_arc_execution {capacity : Usize}
    (oid : ObjectIdentifier capacity) (arc : U32) (width : Nat)
    (hwidth : OidSpec.Width arc.val width) :
    (if oid.ber.length.val + width ≤ capacity.val then
      ∃ out, oid.push_arc arc = .ok (.Ok out) ∧
        out.ber.length.val = (oid.ber.length.val + width) % 256 ∧
        Written oid.ber.bytes out.ber.bytes arc.val oid.ber.length.val 0 width
    else oid.push_arc arc = .ok (.Err .Length)) := by
  obtain ⟨n, hn, hmin, hmax⟩ := base128_len_spec arc
  have hw : n.val = width := OidSpec.width_unique hmin hwidth
  let start := UScalar.cast .Usize oid.ber.length
  have hstart : start.val = oid.ber.length.val := U8.cast_Usize_val_eq _
  let state : encoder.Encoder capacity := ⟨.Body, oid.ber.bytes, start⟩
  have hextend : encoder.Encoder.extend oid = .ok state := by simp [encoder.Encoder.extend, state, start, lift]
  obtain ⟨finish, hadd, hfinish⟩ := checked_add_some start n (by
    have bound := oid.ber.length.hBounds
    change oid.ber.length.val < 256 at bound
    rw [hstart]
    scalar_tac)
  have hfin : finish.val = oid.ber.length.val + width := by omega
  unfold ObjectIdentifier.push_arc
  simp only [hextend, bind_ok]
  have hencode : state.arc arc = state.encode_base128 arc := by rfl
  rw [hencode]
  unfold encoder.Encoder.encode_base128
  have hadd' : state.cursor.checked_add n = some finish := hadd
  simp only [hn, bind_ok, lift, hadd']
  by_cases hfit : oid.ber.length.val + width ≤ capacity.val
  · have hgood : ¬ capacity.val < finish.val := by omega
    rw [if_pos hfit]
    simp [hgood]
    obtain ⟨after, hafter, _, hlast, hbytes⟩ :=
      write_base128_spec state arc 0#usize n (by scalar_tac) hmax (by
        change start.val + (n.val - (0#usize).val) ≤ capacity.val
        simp [hstart, hw, hfit])
    have hoff : after.cursor.val = oid.ber.length.val + width := by
      simpa [state, hstart, hw] using hlast
    have hnzero : after.cursor ≠ 0#usize := by
      have hpositive := hwidth.1
      scalar_tac
    let result : ObjectIdentifier capacity :=
      ⟨⟨UScalar.cast .U8 after.cursor, after.bytes⟩⟩
    refine ⟨result, ?_, ?_, ?_⟩
    · simpa [state, hafter, encoder.Encoder.finish, lift, hnzero, result]
    · change (UScalar.cast .U8 after.cursor).val = _
      simpa [UScalar.cast_val_eq, UScalarTy.numBits, hoff]
    · simpa [state, result, hstart, hw] using hbytes
  · have hover : capacity.val < finish.val := by omega
    simp [hfit, hover]


/-- The append writes the canonical base-128 octets and leaves every other slot
    unchanged. The stored length follows the release's one-byte cast. -/
theorem push_arc_spec {capacity : Usize}
    (oid : ObjectIdentifier capacity) (arc : U32) (width : Nat)
    (hwidth : OidSpec.Width arc.val width) :
    if oid.ber.length.val + width ≤ capacity.val then
      ∃ out, oid.push_arc arc = .ok (.Ok out) ∧
        out.ber.length.val = (oid.ber.length.val + width) % 256 ∧
        ∀ j : Nat, j < capacity.val →
          (out.ber.bytes[j]!).val =
            if oid.ber.length.val ≤ j ∧ j < oid.ber.length.val + width then
              OidSpec.octet arc.val (j - oid.ber.length.val) width
            else (oid.ber.bytes[j]!).val
    else oid.push_arc arc = .ok (.Err .Length) := by
  simpa [Written] using push_arc_execution oid arc width hwidth

/-- Every represented input has a canonical width and a terminating append
    result with the release's exact capacity and stored-length behavior. -/
theorem push_arc_total {capacity : Usize}
    (oid : ObjectIdentifier capacity) (arc : U32) :
    ∃ width : Nat, OidSpec.Width arc.val width ∧
      (if oid.ber.length.val + width ≤ capacity.val then
        ∃ out, oid.push_arc arc = .ok (.Ok out) ∧
          out.ber.length.val = (oid.ber.length.val + width) % 256 ∧
          ∀ j : Nat, j < capacity.val →
            (out.ber.bytes[j]!).val =
              if oid.ber.length.val ≤ j ∧ j < oid.ber.length.val + width then
                OidSpec.octet arc.val (j - oid.ber.length.val) width
              else (oid.ber.bytes[j]!).val
      else oid.push_arc arc = .ok (.Err .Length)) := by
  obtain ⟨width, _, hwidth, _⟩ := base128_len_spec arc
  exact ⟨width.val, hwidth, push_arc_spec oid arc width.val hwidth⟩

/-- An append crossing the one-byte length boundary can succeed with length zero. -/
theorem push_arc_length_wrap :
    let old : ObjectIdentifier 256#usize :=
      ⟨⟨255#u8, Array.repeat 256#usize 42#u8⟩⟩
    ∃ out, old.push_arc 0#u32 = .ok (.Ok out) ∧ out.ber.length.val = 0 := by
  dsimp only
  have hw : OidSpec.Width (0#u32).val 1 := by
    change 0 < 1 ∧ 0 < 128 ^ (1 : Nat) ∧ (1 = 1 ∨ 128 ^ (1 - 1) ≤ 0)
    decide
  have h := push_arc_spec
    (⟨⟨255#u8, Array.repeat 256#usize 42#u8⟩⟩ : ObjectIdentifier 256#usize)
    0#u32 1 hw
  have hfit : (255#u8).val + 1 ≤ (256#usize).val := by decide
  rw [if_pos hfit] at h
  obtain ⟨out, hout, hlength, _⟩ := h
  exact ⟨out, hout, hlength.trans (by decide)⟩

end OidProof
