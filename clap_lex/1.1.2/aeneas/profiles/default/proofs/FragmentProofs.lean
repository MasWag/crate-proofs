import CursorFragments

open Aeneas Aeneas.Std Result

namespace clap_lex_cursor_fragments

private theorem slice_lookup {T : Type} (items : Slice T) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) items index =
      ok (items.val[index.val]?) := by
  rfl

private theorem increment_value (index : Usize) :
    (core.num.Usize.saturating_add index 1#usize).val = min (index.val + 1) Usize.max := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, UScalar.max_USize_eq]
  rw [Nat.mod_eq_of_lt, Nat.min_comm]
  · simp
  · apply lt_of_le_of_lt (min_le_left _ _)
    simp only [Usize.max, Usize.numBits]
    have positive : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
    omega

theorem cursor_next_spec {T : Type} (items : Slice T) (cursor : ArgCursor) :
    ∃ out, cursor_next items cursor = ok out ∧
      out.1 = items.val[cursor.cursor.val]? ∧
      out.2.cursor.val = min (cursor.cursor.val + 1) Usize.max := by
  simp [cursor_next, slice_lookup, lift, increment_value]

theorem cursor_peek_spec {T : Type} (items : Slice T) (cursor : ArgCursor) :
    cursor_peek items cursor = ok (items.val[cursor.cursor.val]?) := by
  simp [cursor_peek, slice_lookup]

theorem parsed_arg_identity_spec (bytes : Slice U8) :
    ∃ parsed, ParsedArg.new bytes = ok parsed ∧ ParsedArg.to_value_os parsed = ok bytes := by
  exact ⟨⟨bytes⟩, rfl, rfl⟩

end clap_lex_cursor_fragments
