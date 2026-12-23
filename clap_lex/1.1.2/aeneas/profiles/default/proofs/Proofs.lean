import CursorSpec

open Aeneas Aeneas.Std Result

namespace clap_lex

theorem cursor_spec (args : RawArgs) :
    ∃ out, RawArgs.cursor args = ok out ∧ out.cursor.val = 0 := by
  exact ⟨⟨0#usize⟩, rfl, by simp⟩

theorem cursor_clone_spec (cursor : ArgCursor) :
    ArgCursor.Insts.CoreCloneClone.clone cursor = ok cursor := by
  cases cursor
  simp [ArgCursor.Insts.CoreCloneClone.clone, lift]

private theorem vec_clone_identity {T : Type} (cloner : core.clone.Clone T)
    (values : alloc.vec.Vec T) (preserves : ∀ value, cloner.clone value = ok value) :
    alloc.vec.CloneVec.clone cloner values = ok values := by
  cases values with
  | mk values =>
    simp only [alloc.vec.CloneVec.clone]
    have spec := @Slice.clone_spec T cloner.clone values (fun value _ => preserves value)
    generalize Slice.clone cloner.clone values = result at spec ⊢
    cases result <;> simp_all

private theorem os_string_clone_identity (value : std.ffi.os_str.OsString) :
    std.ffi.os_str.OsString.Insts.CoreCloneClone.clone value = ok value := by
  have step := vec_clone_identity core.clone.CloneU8 value.inner.inner (fun _ => rfl)
  cases value with
  | mk buffer =>
    cases buffer
    simp_all [std.ffi.os_str.OsString.Insts.CoreCloneClone.clone]

theorem raw_args_clone_spec (args : RawArgs) :
    RawArgs.Insts.CoreCloneClone.clone args = ok args := by
  have step := vec_clone_identity std.ffi.os_str.OsString.Insts.CoreCloneClone
    args.items os_string_clone_identity
  cases args
  simp_all [RawArgs.Insts.CoreCloneClone.clone]

theorem cursor_eq_spec (left right : ArgCursor) :
    ArgCursor.Insts.CoreCmpPartialEqArgCursor.eq left right =
      ok (decide (left.cursor.val = right.cursor.val)) := by
  simp [ArgCursor.Insts.CoreCmpPartialEqArgCursor.eq, UScalar.eq_equiv]

theorem cursor_cmp_spec (left right : ArgCursor) :
    ArgCursor.Insts.CoreCmpOrd.cmp left right =
      ok (compare left.cursor.val right.cursor.val) := by
  simp [ArgCursor.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp]

theorem cursor_partial_cmp_spec (left right : ArgCursor) :
    ArgCursor.Insts.CoreCmpPartialOrdArgCursor.partial_cmp left right =
      ok (some (compare left.cursor.val right.cursor.val)) := by
  simp [ArgCursor.Insts.CoreCmpPartialOrdArgCursor.partial_cmp, cursor_cmp_spec]

private theorem i64_sat_add_value (left right : I64) :
    (core.num.I64.saturating_add left right).val =
      max (-2^63) (min (2^63 - 1) (left.val + right.val)) := by
  simp only [core.num.I64.saturating_add, IScalar.saturating_add, IScalar.val,
    BitVec.toInt_ofInt, IScalar.min, IScalar.max, IScalarTy.numBits]
  apply Arith.Int.bmod_pow2_eq_of_inBounds 63
  · exact le_max_left _ _
  · have h := min_le_left (2^63 - 1 : Int) (left.bv.toInt + right.bv.toInt)
    omega

private theorem signed64_cast (width : System.Platform.numBits = 64) (value : Usize) :
    (UScalar.hcast .I64 value).val = signed64 value.val := by
  have bound := value.hmax
  simp only [UScalarTy.Usize_numBits_eq, width] at bound
  simp only [UScalar.hcast_val_eq, IScalarTy.numBits, signed64, Int.bmod]
  have mod_eq : (value.val : Int) % (2^64 : Int) = value.val := by
    apply Int.emod_eq_of_lt <;> omega
  norm_num at mod_eq ⊢
  rw [mod_eq]
  split <;> split <;> omega

private theorem u64_to_usize (width : System.Platform.numBits = 64) (value : U64) :
    (UScalar.cast .Usize value).val = value.val := by
  rw [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq, width]
  exact Nat.mod_eq_of_lt value.hmax

private theorem nonnegative_to_u64 (value : I64) (nonneg : 0 ≤ value.val) :
    (IScalar.hcast .U64 value).val = value.val.toNat := by
  have bound := value.hmax
  simp only [IScalarTy.numBits] at bound
  rw [IScalar.hcast_val_eq, UScalarTy.numBits, Int.emod_eq_of_lt nonneg]
  omega

private theorem relative_seek (width : System.Platform.numBits = 64) (base : Usize)
    (offset : I64) :
    (IScalar.hcast .U64 (core.cmp.impls.OrdI64.max
      (core.num.I64.saturating_add (UScalar.hcast .I64 base) offset) 0#i64)).val =
      (max 0 (min (2^63 - 1) (signed64 base.val + offset.val))).toNat := by
  rw [nonnegative_to_u64]
  · rw [core.cmp.impls.OrdI64.max_val, i64_sat_add_value, signed64_cast width]
    have h : (0#i64 : I64).val = 0 := by simp
    rw [h]
    omega
  · rw [core.cmp.impls.OrdI64.max_val]
    simp

theorem seek_spec (args : RawArgs) (cursor : ArgCursor) (position : core.io.seek.SeekFrom)
    (width : System.Platform.numBits = 64) :
    ∃ out, RawArgs.seek args cursor position = ok out ∧
      out.cursor.val = seekPosition args.items.val.length cursor.cursor.val position := by
  cases position <;> simp [RawArgs.seek, seekPosition, lift, u64_to_usize width, relative_seek width, Nat.min_comm]

end clap_lex
