module
public import BitflagsGeneric
@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result
open bitflags.traits

namespace BitflagsGenericProofs

/-- Laws for the required representation and bit operations of the trait dictionary.
The encoding covers all bit patterns, including unknown bits. -/
structure Laws {F : Type} {n : Nat} (d : Flags F (BitVec n))
    (bits : F → BitVec n) (make : BitVec n → F) : Prop where
  read : ∀ x, d.bits x = ok (bits x)
  retain : ∀ v, d.from_bits_retain v = ok (make v)
  roundtrip : ∀ v, bits (make v) = v
  empty : d.BitsInst.EMPTY = ok 0
  and : ∀ a b, d.BitsInst.coreopsbitBitAndInst.bitand a b = ok (a &&& b)
  or : ∀ a b, d.BitsInst.coreopsbitBitOrInst.bitor a b = ok (a ||| b)
  xor : ∀ a b, d.BitsInst.coreopsbitBitXorInst.bitxor a b = ok (a ^^^ b)
  not : ∀ a, d.BitsInst.coreopsbitNotInst.not a = ok (~~~a)
  eq : ∀ a b, d.BitsInst.corecmpPartialEqInst.eq a b = ok (decide (a = b))
  ne : ∀ a b, d.BitsInst.corecmpPartialEqInst.ne a b = ok (decide (a ≠ b))

variable {F : Type} {n : Nat} {d : Flags F (BitVec n)}
variable {bits : F → BitVec n} {make : BitVec n → F}
variable (h : Laws d bits make)

include h in
theorem empty_spec : Flags.empty.default d = ok (make 0) := by
  simp [Flags.empty.default, h.empty, h.retain]

include h in
theorem is_empty_spec (x : F) :
    Flags.is_empty.default d x = ok (decide (bits x = 0)) := by
  simp [Flags.is_empty.default, h.read, h.empty, h.eq]

include h in
theorem intersects_spec (x y : F) :
    Flags.intersects.default d x y = ok (decide (bits x &&& bits y ≠ 0)) := by
  simp [Flags.intersects.default, h.read, h.and, h.empty, h.ne]

include h in
theorem contains_spec (x y : F) :
    Flags.contains.default d x y = ok (decide (bits x &&& bits y = bits y)) := by
  simp [Flags.contains.default, h.read, h.and, h.eq]

include h in
theorem intersection_spec (x y : F) :
    Flags.intersection.default d x y = ok (make (bits x &&& bits y)) := by
  simp [Flags.intersection.default, h.read, h.and, h.retain]

include h in
theorem union_spec (x y : F) :
    Flags.union.default d x y = ok (make (bits x ||| bits y)) := by
  simp [Flags.union.default, h.read, h.or, h.retain]

include h in
theorem difference_spec (x y : F) :
    Flags.difference.default d x y = ok (make (bits x &&& ~~~bits y)) := by
  simp [Flags.difference.default, h.read, h.not, h.and, h.retain]

include h in
theorem symmetric_difference_spec (x y : F) :
    Flags.symmetric_difference.default d x y = ok (make (bits x ^^^ bits y)) := by
  simp [Flags.symmetric_difference.default, h.read, h.xor, h.retain]

include h in
theorem insert_spec (x y : F)
    (unionLaw : ∀ a b, d.union a b = ok (make (bits a ||| bits b))) :
    Flags.insert.default d x y = ok (make (bits x ||| bits y)) := by
  simp [Flags.insert.default, h.read, h.retain, h.roundtrip, unionLaw]

include h in
theorem remove_spec (x y : F)
    (differenceLaw : ∀ a b, d.difference a b = ok (make (bits a &&& ~~~bits b))) :
    Flags.remove.default d x y = ok (make (bits x &&& ~~~bits y)) := by
  simp [Flags.remove.default, h.read, h.retain, h.roundtrip, differenceLaw]

include h in
theorem toggle_spec (x y : F)
    (symmetricDifferenceLaw : ∀ a b, d.symmetric_difference a b = ok (make (bits a ^^^ bits b))) :
    Flags.toggle.default d x y = ok (make (bits x ^^^ bits y)) := by
  simp [Flags.toggle.default, h.read, h.retain, h.roundtrip, symmetricDifferenceLaw]

theorem set_spec (x y : F) (value : Bool)
    (insertLaw : ∀ a b, d.insert a b = ok (make (bits a ||| bits b)))
    (removeLaw : ∀ a b, d.remove a b = ok (make (bits a &&& ~~~bits b))) :
    Flags.set.default d x y value =
      ok (make (if value then bits x ||| bits y else bits x &&& ~~~bits y)) := by
  cases value <;> simp [Flags.set.default, insertLaw, removeLaw]

theorem clear_spec (x : F) (emptyLaw : d.empty = ok (make (0 : BitVec n))) :
    Flags.clear.default d x = ok (make 0) := by
  simp [Flags.clear.default, emptyLaw]

variable {mask : BitVec n}

include h in
theorem known_bits_spec (x : F) (allLaw : d.all = ok (make mask)) :
    Flags.known_bits.default d x = ok (bits x &&& mask) := by
  simp [Flags.known_bits.default, h.read, h.roundtrip, h.and, allLaw]

include h in
theorem unknown_bits_spec (x : F) (allLaw : d.all = ok (make mask)) :
    Flags.unknown_bits.default d x = ok (bits x &&& ~~~mask) := by
  simp [Flags.unknown_bits.default, h.read, h.roundtrip, h.not, h.and, allLaw]

include h in
theorem contains_unknown_bits_spec (x : F)
    (unknownBitsLaw : ∀ a, d.unknown_bits a = ok (bits a &&& ~~~mask)) :
    Flags.contains_unknown_bits.default d x = ok (decide (bits x &&& ~~~mask ≠ 0)) := by
  simp [Flags.contains_unknown_bits.default, h.empty, h.ne, unknownBitsLaw]

include h in
theorem is_all_spec (x : F) (allLaw : d.all = ok (make mask)) :
    Flags.is_all.default d x = ok (decide (bits x &&& mask = mask)) := by
  simp [Flags.is_all.default, h.read, h.roundtrip, h.or, h.eq, allLaw]
  congr 1
  constructor
  · intro hOr
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hAt := congrArg (fun a : BitVec n => a.getLsbD i) hOr
    simp at hAt ⊢
    revert hAt
    cases mask.getLsbD i <;> cases (bits x).getLsbD i <;> decide
  · intro hAnd
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have hAt := congrArg (fun a : BitVec n => a.getLsbD i) hAnd
    simp at hAt ⊢
    revert hAt
    cases mask.getLsbD i <;> cases (bits x).getLsbD i <;> decide

include h in
theorem from_bits_truncate_spec (x : BitVec n) (allLaw : d.all = ok (make mask)) :
    Flags.from_bits_truncate.default d x = ok (make (x &&& mask)) := by
  simp [Flags.from_bits_truncate.default, h.read, h.roundtrip, h.and, h.retain, allLaw]

include h in
theorem from_bits_spec (x : BitVec n)
    (truncateLaw : ∀ a, d.from_bits_truncate a = ok (make (a &&& mask))) :
    Flags.from_bits.default d x =
      ok (if x &&& mask = x then some (make x) else none) := by
  simp [Flags.from_bits.default, h.read, h.roundtrip, h.eq, truncateLaw]
  split <;> simp_all

include h in
theorem truncate_spec (x : F)
    (truncateLaw : ∀ a, d.from_bits_truncate a = ok (make (a &&& mask))) :
    Flags.truncate.default d x = ok (make (bits x &&& mask)) := by
  simp [Flags.truncate.default, h.read, truncateLaw]

include h in
theorem complement_spec (x : F)
    (truncateLaw : ∀ a, d.from_bits_truncate a = ok (make (a &&& mask))) :
    Flags.complement.default d x = ok (make (~~~bits x &&& mask)) := by
  simp [Flags.complement.default, h.read, h.not, truncateLaw]

end BitflagsGenericProofs
