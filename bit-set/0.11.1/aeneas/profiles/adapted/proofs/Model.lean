import BitSetAdapted
import Mathlib.Data.Finset.Sort

/-!
# Abstract model of `BitSet<u32>` (specification.md §2)

Definitions only; nothing here is a proof obligation. The same text (with a
different generated import) is used by the `default` profile.
-/

open Aeneas Aeneas.Std Result

namespace BitSetModel
open bit_set

/-- Number of set bits of a `u32`. -/
def popcount (x : U32) : Nat := ((List.range 32).filter (fun i => x.val.testBit i)).length

/-- **Trusted premise T5** (specification change log, 2026-12-14): the
`BitBlock` instance for `u32` behaves as bit-vec 0.10.1's `bit_block_impl!`
for `u32` together with core's debug-mode `u32` operators: `bits() = 32`,
`bytes() = 4`, `zero() = 0`, `one() = 1`, `count_ones` is the population
count, `from_byte` is the zero extension, the operators are the `u32`
operations with Rust's debug overflow/shift panics, and `Clone` of a `Copy`
value is the identity. The pinned Aeneas library has no by-value `core::ops`
models for `u32` nor `u32::count_ones`, so extracting the instance would emit
axioms; theorems therefore quantify over every instance with these laws. -/
structure LawfulU32 (I : bit_vec.BitBlock U32) : Prop where
  bits : I.bits = ok 32#usize
  bytes : I.bytes = ok 4#usize
  zero : I.zero = ok 0#u32
  one : I.one = ok 1#u32
  clone : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = ok x
  add : ∀ x y, I.coreopsarithAddInst.add x y = x + y
  sub : ∀ x y, I.coreopsarithSubInst.sub x y = x - y
  rem : ∀ x y, I.coreopsarithRemInst.rem x y = x % y
  shl : ∀ (x : U32) (n : Usize), I.coreopsbitShlSelfUsizeSelfInst.shl x n = x <<< n
  shr : ∀ (x : U32) (n : Usize), I.coreopsbitShrSelfUsizeSelfInst.shr x n = x >>> n
  not : ∀ x, I.coreopsbitNotInst.not x = ok (~~~x)
  and : ∀ x y, I.coreopsbitBitAndInst.bitand x y = ok (x &&& y)
  or : ∀ x y, I.coreopsbitBitOrInst.bitor x y = ok (x ||| y)
  xor : ∀ x y, I.coreopsbitBitXorInst.bitxor x y = ok (x ^^^ y)
  or_assign : ∀ x y, I.coreopsbitBitOrAssignInst.bitor_assign x y = ok (x ||| y)
  eq : ∀ x y, I.corecmpEqInst.partialEqInst.eq x y = ok (decide (x = y))
  ne : ∀ x y, I.corecmpEqInst.partialEqInst.ne x y = ok (decide (x ≠ y))
  count_ones : ∀ x, ∃ c, I.count_ones x = ok c ∧ c.val = popcount x
  from_byte : ∀ b : U8, ∃ y, I.from_byte b = ok y ∧ y.val = b.val

/-- `bit(i)`: bit `i mod 32` of block `⌊i/32⌋`, least significant first. -/
def bitAt (st : List U32) (i : Nat) : Bool :=
  match st[i / 32]? with
  | some b => b.val.testBit (i % 32)
  | none => false

/-- Invariant I of a `BitVec<u32>` (I1 storage length, I2 zero spare bits). -/
structure Inv (bv : bit_vec.BitVec U32) : Prop where
  len : bv.storage.val.length = (bv.nbits.val + 31) / 32
  tail : ∀ i, bv.nbits.val ≤ i → bitAt bv.storage.val i = false

/-- `Valid(s) := I(s.bit_vec)`. -/
def Valid (s : set.BitSet U32) : Prop := Inv s.bit_vec

/-- Elements of a bit vector: `{ i < nbits | bit(i) }`. -/
def elemsBV (bv : bit_vec.BitVec U32) : Finset Nat :=
  (Finset.range bv.nbits.val).filter (fun i => bitAt bv.storage.val i = true)

/-- `elems(s)`. -/
def elems (s : set.BitSet U32) : Finset Nat := elemsBV s.bit_vec

/-- `nbits(s)`, observable as `get_ref().len()`. -/
def nbits (s : set.BitSet U32) : Nat := s.bit_vec.nbits.val

/-- `L(s)`, the number of storage blocks. -/
def nblocks (s : set.BitSet U32) : Nat := s.bit_vec.storage.val.length

/-- `enum(S)`: the strictly increasing list of a finite set. -/
def enum (S : Finset Nat) : List Nat := S.sort (· ≤ ·)

/-- `lex`: the lexicographic comparison used by `Iterator::cmp`. -/
def lex : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => if x < y then .lt else if y < x then .gt else lex xs ys

/-- `P-SIZE(s)`: `nbits(s) ≤ U − w`. -/
def PSize (s : set.BitSet U32) : Prop := nbits s + 32 ≤ Usize.max + 1

/-! ## Iterator abstraction (specification.md §5, reachable states)

An iterator value `it` *represents* the list `r` when it will yield exactly
`r`. The constructor theorems establish the representation of `enum S`, and
the `next`/`count`/`size_hint`/`clone` theorems are stated for every
represented state, so they cover every reachable state. -/

/-- Elements contributed by block `b` placed at bit offset `off`. -/
def blockElems (b : U32) (off : Nat) : List Nat :=
  ((List.range 32).filter (fun j => b.val.testBit j)).map (off + ·)

/-- Elements of consecutive blocks starting at bit offset `off`. -/
def blocksElems : List U32 → Nat → List Nat
  | [], _ => []
  | b :: bs, off => blockElems b off ++ blocksElems bs (off + 32)

/-- The merge operation of an `OpAdapted` on `u32` blocks. -/
def mergeOp : adapted.OpAdapted → U32 → U32 → U32
  | .Or, x, y => x ||| y
  | .And, x, y => x &&& y
  | .AndNot, x, y => x &&& ~~~y
  | .Xor, x, y => x ^^^ y

/-- `TwoBitPositions`: blocks of both sides, the shorter padded with zeros. -/
def zipMerge (op : adapted.OpAdapted) : List U32 → List U32 → List U32
  | [], [] => []
  | a :: xs, [] => mergeOp op a 0#u32 :: zipMerge op xs []
  | [], b :: bs => mergeOp op 0#u32 b :: zipMerge op [] bs
  | a :: xs, b :: bs => mergeOp op a b :: zipMerge op xs bs

/-- Well-formed `Blocks` tail: the position is within the slice. -/
def BlocksWF (t : adapted.BlocksAdapted U32) : Prop := t.pos.val ≤ t.storage.val.length

/-- Remaining blocks of a `Blocks` tail. -/
def blocksRem (t : adapted.BlocksAdapted U32) : List U32 := t.storage.val.drop t.pos.val

def TwoWF (t : adapted.TwoBitPositionsAdapted U32) : Prop := BlocksWF t.set ∧ BlocksWF t.other

/-- Remaining merged blocks of a `TwoBitPositions` tail. -/
def twoRem (t : adapted.TwoBitPositionsAdapted U32) : List U32 :=
  zipMerge t.merge (blocksRem t.set) (blocksRem t.other)

/-- `BlockIter` over a tail with remaining blocks `rem it.tail` represents `r`. -/
def IterRepr {T : Type} (rem : T → List U32) (it : adapted.BlockIterAdapted T U32)
    (r : List Nat) : Prop :=
  r = blockElems it.head it.head_offset.val ++ blocksElems (rem it.tail) (it.head_offset.val + 32)
  ∧ it.head_offset.val + 32 * (rem it.tail).length ≤ Usize.max
  ∧ ∀ x ∈ r, x < Usize.max

/-- `Iter` state representing `r`. -/
def IterR (it : adapted.BlockIterAdapted (adapted.BlocksAdapted U32) U32) (r : List Nat) : Prop :=
  BlocksWF it.tail ∧ IterRepr blocksRem it r

/-- `Union`/`Difference`/`SymmetricDifference` state representing `r`. -/
def TwoR (it : adapted.BlockIterAdapted (adapted.TwoBitPositionsAdapted U32) U32) (r : List Nat) : Prop :=
  TwoWF it.tail ∧ IterRepr twoRem it r

/-- `Intersection` state representing `r`: the countdown bounds the rest. -/
def InterR (it : adapted.IntersectionAdapted U32) (r : List Nat) : Prop :=
  TwoR it.iter r ∧ r.length ≤ it.n.val

/-- State-level form of P-SIZE for `size_hint`: `(1 + h) * w` fits. -/
def IterSize {T : Type} (rem : T → List U32) (it : adapted.BlockIterAdapted T U32) : Prop :=
  32 * (1 + (rem it.tail).length) ≤ Usize.max

end BitSetModel
