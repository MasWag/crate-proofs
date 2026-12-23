module
public import Bitflags
@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result
open bitflags.example_generated

namespace BitflagsProofs

def knownMask : Std.U32 := 7#u32

private theorem usize_add_eq (a b c : Usize)
    (hval : a.val + b.val = c.val) : (a + b : Result Usize) = ok c := by
  have hbound : a.val + b.val ≤ UScalar.max UScalarTy.Usize := by
    rw [hval]
    scalar_tac
  have h := UScalar.add_spec (x := a) (y := b) hbound
  generalize heq : (a + b : Result Usize) = result at h ⊢
  cases result using Result.cases with
  | ret z =>
    have hz := (Aeneas.Std.WP.spec_ok z).1 h
    exact congrArg ok (UScalar.eq_of_val_eq (hz.trans hval))
  | vis eff k => simp at h
  | div => simp at h


private theorem internal_all : Field0.all = ok knownMask := by
  simp [Field0.all, Field0.all.ALL, Flags.Insts.BitflagsTraitsFlagsU32.FLAGS,
    Flags.A, Flags.B, Flags.C, Flags.ABC, Flags.from_bits_retain,
    Field0.from_bits_retain, Flags.bits, Field0.bits, bitflags.traits.Flag.new,
    bitflags.traits.Flag.impl.value, bitflags.U32.Insts.BitflagsTraitsBits.EMPTY, lift]
  have add01 : (0#usize + 1#usize : Result Usize) = ok 1#usize :=
    usize_add_eq _ _ _ (by scalar_tac)
  have add11 : (1#usize + 1#usize : Result Usize) = ok 2#usize :=
    usize_add_eq _ _ _ (by scalar_tac)
  have add21 : (2#usize + 1#usize : Result Usize) = ok 3#usize :=
    usize_add_eq _ _ _ (by scalar_tac)
  have add31 : (3#usize + 1#usize : Result Usize) = ok 4#usize :=
    usize_add_eq _ _ _ (by scalar_tac)
  simp [Slice.index_usize, Array.to_slice, Array.make, knownMask, add01, add11, add21, add31]
  rfl

theorem all_spec : Flags.all = ok knownMask := by
  simp [Flags.all, internal_all]

theorem empty_spec : Flags.empty = ok (0#u32) := by
  simp [Flags.empty, Field0.empty, bitflags.U32.Insts.BitflagsTraitsBits.EMPTY]

theorem bits_spec (x : Std.U32) : Flags.bits x = ok x := by
  simp [Flags.bits, Field0.bits]

theorem from_bits_retain_spec (x : Std.U32) : Flags.from_bits_retain x = ok x := by
  simp [Flags.from_bits_retain, Field0.from_bits_retain]

theorem from_bits_truncate_spec (x : Std.U32) :
    Flags.from_bits_truncate x = ok (x &&& knownMask) := by
  simp [Flags.from_bits_truncate, Field0.from_bits_truncate, internal_all, lift]

theorem from_bits_spec (x : Std.U32) :
    Flags.from_bits x =
      ok (if x &&& knownMask = x then some x else none) := by
  simp [Flags.from_bits, Field0.from_bits, Field0.from_bits_truncate, internal_all, lift]
  split <;> simp

theorem is_all_spec (x : Std.U32) :
    Flags.is_all x = ok (decide (x &&& knownMask = knownMask)) := by
  simp [Flags.is_all, Field0.is_all, internal_all, lift]
  simp only [U32.eq_equiv_bv_eq]
  change ((7#32 ||| x.bv) = x.bv) ↔ ((x.bv &&& 7#32) = 7#32)
  constructor
  · intro hOr
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hAt := congrArg (fun a : BitVec 32 => a.getLsbD i) hOr
    simp at hAt ⊢
    revert hAt
    cases (7#32).getLsbD i <;> cases x.bv.getLsbD i <;> decide
  · intro hAnd
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hAt := congrArg (fun a : BitVec 32 => a.getLsbD i) hAnd
    simp at hAt ⊢
    revert hAt
    cases (7#32).getLsbD i <;> cases x.bv.getLsbD i <;> decide

theorem is_empty_spec (x : Std.U32) :
    Flags.is_empty x = ok (decide (x = 0#u32)) := by
  simp [Flags.is_empty, Field0.is_empty, bitflags.U32.Insts.BitflagsTraitsBits.EMPTY]

theorem contains_spec (x y : Std.U32) :
    Flags.contains x y = ok (decide (x &&& y = y)) := by
  simp [Flags.contains, Field0.contains, lift]

theorem intersects_spec (x y : Std.U32) :
    Flags.intersects x y = ok ((x &&& y) != 0#u32) := by
  simp [Flags.intersects, Field0.intersects, lift, bitflags.U32.Insts.BitflagsTraitsBits.EMPTY]

theorem union_spec (x y : Std.U32) : Flags.union x y = ok (x ||| y) := by
  simp [Flags.union, Field0.union, lift]

theorem intersection_spec (x y : Std.U32) : Flags.intersection x y = ok (x &&& y) := by
  simp [Flags.intersection, Field0.intersection, lift]

theorem difference_spec (x y : Std.U32) : Flags.difference x y = ok (x &&& ~~~y) := by
  simp [Flags.difference, Field0.difference, lift]

theorem symmetric_difference_spec (x y : Std.U32) :
    Flags.symmetric_difference x y = ok (x ^^^ y) := by
  simp [Flags.symmetric_difference, Field0.symmetric_difference, lift]

theorem complement_spec (x : Std.U32) :
    Flags.complement x = ok (~~~x &&& knownMask) := by
  simp [Flags.complement, Field0.complement, Field0.from_bits_truncate, internal_all, lift]

theorem insert_spec (x y : Std.U32) : Flags.insert x y = ok (x ||| y) := by
  simp [Flags.insert, Field0.insert, lift, Field0.union]

theorem remove_spec (x y : Std.U32) : Flags.remove x y = ok (x &&& ~~~y) := by
  simp [Flags.remove, Field0.remove, lift, Field0.difference]

theorem toggle_spec (x y : Std.U32) : Flags.toggle x y = ok (x ^^^ y) := by
  simp [Flags.toggle, Field0.toggle, lift, Field0.symmetric_difference]

theorem set_spec (x y : Std.U32) (value : Bool) :
    Flags.set x y value = ok (if value then x ||| y else x &&& ~~~y) := by
  cases value <;> simp [Flags.set, Field0.set, Field0.insert, Field0.remove,
    Field0.union, Field0.difference, lift]

theorem bitand_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsBitBitAndFlagsFlags.bitand x y = ok (x &&& y) := by
  simp [Flags.Insts.CoreOpsBitBitAndFlagsFlags.bitand, intersection_spec]

theorem bitor_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsBitBitOrFlagsFlags.bitor x y = ok (x ||| y) := by
  simp [Flags.Insts.CoreOpsBitBitOrFlagsFlags.bitor, union_spec]

theorem bitxor_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsBitBitXorFlagsFlags.bitxor x y = ok (x ^^^ y) := by
  simp [Flags.Insts.CoreOpsBitBitXorFlagsFlags.bitxor, symmetric_difference_spec]

theorem not_spec (x : Std.U32) :
    Flags.Insts.CoreOpsBitNotFlags.not x = ok (~~~x &&& knownMask) := by
  simp [Flags.Insts.CoreOpsBitNotFlags.not, complement_spec]

theorem bitand_assign_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsBitBitAndAssignFlags.bitand_assign x y = ok (x &&& y) := by
  simp [Flags.Insts.CoreOpsBitBitAndAssignFlags.bitand_assign, bits_spec, from_bits_retain_spec, intersection_spec]

theorem bitor_assign_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsBitBitOrAssignFlags.bitor_assign x y = ok (x ||| y) := by
  simp [Flags.Insts.CoreOpsBitBitOrAssignFlags.bitor_assign, insert_spec]

theorem bitxor_assign_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsBitBitXorAssignFlags.bitxor_assign x y = ok (x ^^^ y) := by
  simp [Flags.Insts.CoreOpsBitBitXorAssignFlags.bitxor_assign, toggle_spec]

theorem sub_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsArithSubFlagsFlags.sub x y = ok (x &&& ~~~y) := by
  simp [Flags.Insts.CoreOpsArithSubFlagsFlags.sub, difference_spec]

theorem sub_assign_spec (x y : Std.U32) :
    Flags.Insts.CoreOpsArithSubAssignFlags.sub_assign x y = ok (x &&& ~~~y) := by
  simp [Flags.Insts.CoreOpsArithSubAssignFlags.sub_assign, remove_spec]

theorem flag_new_spec {B : Type} (flagName : Str) (value : B) :
    bitflags.traits.Flag.new flagName value = ok { «name» := flagName, value } := rfl

theorem flag_name_spec {B : Type} (flag : bitflags.traits.Flag B) :
    bitflags.traits.Flag.impl.name flag = ok flag.name := rfl

theorem flag_value_spec {B : Type} (flag : bitflags.traits.Flag B) :
    bitflags.traits.Flag.impl.value flag = ok flag.value := rfl

theorem a_spec : Flags.A = ok 1#u32 := by
  simp [Flags.A, from_bits_retain_spec]

theorem b_spec : Flags.B = ok 2#u32 := by
  simp [Flags.B, from_bits_retain_spec]

theorem c_spec : Flags.C = ok 4#u32 := by
  simp [Flags.C, from_bits_retain_spec]

theorem abc_spec : Flags.ABC = ok 7#u32 := by
  simp [Flags.ABC, from_bits_retain_spec, a_spec, b_spec, c_spec, bits_spec, lift]
  rfl

theorem field0_bits_mut_spec (x : Std.U32) :
    Field0.bits_mut x = ok (x, fun replacement => replacement) := rfl

theorem field0_as_ref_spec (x : Std.U32) :
    Field0.Insts.CoreConvertAsRefU32.as_ref x = ok x := rfl

theorem field0_from_spec (x : Std.U32) :
    Field0.Insts.CoreConvertFromU32.from x = ok x := rfl

theorem field0_default_spec :
    Field0.Insts.CoreDefaultDefault.default = ok 0#u32 := by
  simp [Field0.Insts.CoreDefaultDefault.default, Field0.empty,
    bitflags.U32.Insts.BitflagsTraitsBits.EMPTY]

theorem field0_clone_spec (x : Std.U32) :
    Field0.Insts.CoreCloneClone.clone x = ok x := rfl

theorem field0_eq_spec (x y : Std.U32) :
    Field0.Insts.CoreCmpPartialEqField0.eq x y = ok (decide (x = y)) := rfl

theorem field0_cmp_spec (x y : Std.U32) :
    Field0.Insts.CoreCmpOrd.cmp x y = ok (compare x.val y.val) := rfl

theorem field0_partial_cmp_spec (x y : Std.U32) :
    Field0.Insts.CoreCmpPartialOrdField0.partial_cmp x y =
      ok (some (compare x.val y.val)) := by
  simp [Field0.Insts.CoreCmpPartialOrdField0.partial_cmp, field0_cmp_spec]

end BitflagsProofs
