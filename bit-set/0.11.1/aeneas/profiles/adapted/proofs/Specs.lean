import Model

/-!
# Formal statements of the bit-set contracts (profile `adapted`)

Each `*_spec` is the Lean form of a numbered contract of specification.md,
stated over the extracted bodies of `.work/adapted` (release bodies plus the
disclosed add-only `src/adapted.rs`). Every statement quantifies over a
`BitBlock U32` instance `I` satisfying `LawfulU32` (premise T5) and assumes
T1 (`Valid`) on every input set. Theorems in `Proofs/` prove exactly these
propositions (`theorem foo : foo_spec`). Nothing here is assumed.
-/

open Aeneas Aeneas.Std Result
open BitSetModel

namespace BitSetSpecs
open bit_set

/-- Abbreviation for the `Iter` type of the adapted model. -/
abbrev Iter := adapted.BlockIterAdapted (adapted.BlocksAdapted U32) U32
/-- Abbreviation for the `Union`/`Difference`/`SymmetricDifference` type. -/
abbrev Two := adapted.BlockIterAdapted (adapted.TwoBitPositionsAdapted U32) U32

abbrev iterInst := adapted.BlocksAdapted.Insts.Bit_setAdaptedNextBlockAdapted U32
abbrev twoInst (I : bit_vec.BitBlock U32) :=
  adapted.TwoBitPositionsAdapted.Insts.Bit_setAdaptedNextBlockAdapted I

/-! ## C4 `from_bytes_general` (B = u32) -/

def from_bytes_general_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (bytes : Slice U8),
    8 * bytes.val.length ≤ Usize.max →
    ∃ s, adapted.from_bytes_general_adapted I bytes = ok s ∧ Valid s ∧
      nbits s = 8 * bytes.val.length ∧ nblocks s = (8 * bytes.val.length + 31) / 32 ∧
      ∀ i, i ∈ elems s ↔ (i < 8 * bytes.val.length ∧
        ∃ b, bytes.val[i / 8]? = some b ∧ b.val.testBit (7 - i % 8) = true)

def from_bytes_general_overflow_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (bytes : Slice U8),
    ¬ (8 * bytes.val.length ≤ Usize.max) →
    ∃ e, adapted.from_bytes_general_adapted I bytes = fail e

/-! ## C10 `shrink_to_fit` -/

def shrink_to_fit_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    (∀ m ∈ elems s, m + 32 < Usize.max + 1) →
    ∃ s', adapted.shrink_to_fit_adapted I s = ok s' ∧ Valid s' ∧ elems s' = elems s ∧
      (elems s = ∅ → nbits s' = 0) ∧
      (∀ m, m ∈ elems s → (∀ x ∈ elems s, x ≤ m) → nbits s' = 32 * (m / 32 + 1)) ∧
      nblocks s' * 32 = nbits s'

/-! ## C11–C14 in-place set operations -/

def union_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', adapted.union_with_adapted I a b = ok a' ∧ Valid a' ∧
      elems a' = elems a ∪ elems b ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

def intersect_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', adapted.intersect_with_adapted I a b = ok a' ∧ Valid a' ∧
      elems a' = elems a ∩ elems b ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

def difference_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', adapted.difference_with_adapted I a b = ok a' ∧ Valid a' ∧
      elems a' = elems a \ elems b ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

def symmetric_difference_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', adapted.symmetric_difference_with_adapted I a b = ok a' ∧ Valid a' ∧
      elems a' = symmDiff (elems a) (elems b) ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

/-! ## C15–C18 queries and clearing -/

def count_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∃ c, adapted.count_adapted I s = ok c ∧ c.val = (elems s).card

def len_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∃ c, adapted.len_adapted I s = ok c ∧ c.val = (elems s).card

def is_empty_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    adapted.is_empty_adapted I s = ok (decide (elems s = ∅))

def make_empty_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∃ s', adapted.make_empty_adapted I s = ok s' ∧ Valid s' ∧ elems s' = ∅ ∧
      nbits s' = nbits s ∧ nblocks s' = nblocks s

def clear_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∃ s', adapted.clear_adapted I s = ok s' ∧ Valid s' ∧ elems s' = ∅ ∧
      nbits s' = nbits s ∧ nblocks s' = nblocks s

def reset_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∃ s', adapted.reset_adapted I s = ok s' ∧ Valid s' ∧ elems s' = ∅ ∧
      nbits s' = 0 ∧ nblocks s' = 0

/-! ## C24 `remove` (adapted `BitVec::set`) -/

def remove_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ v : Usize, ∃ r s', adapted.remove_adapted I s v = ok (r, s') ∧
      r = decide (v.val ∈ elems s) ∧ Valid s' ∧ elems s' = (elems s).erase v.val ∧
      nbits s' = nbits s ∧ nblocks s' = nblocks s ∧ (v.val ∉ elems s → s' = s)

/-! ## C19 `contains` (release body, called by the adapted code) -/

def contains_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ v : Usize, set.BitSet.contains I s v = ok (decide (v.val ∈ elems s))

/-! ## C20–C22 set predicates -/

def is_disjoint_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    adapted.is_disjoint_adapted I a b = ok (decide (elems a ∩ elems b = ∅))

def is_subset_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    adapted.is_subset_adapted I a b = ok (decide (elems a ⊆ elems b))

def is_superset_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    adapted.is_superset_adapted I a b = ok (decide (elems b ⊆ elems a))

/-! ## C23 `insert`, C25 `truncate` -/

def insert_present_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ v : Usize, v.val ∈ elems s → adapted.insert_adapted I s v = ok (false, s)

def insert_absent_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ v : Usize, v.val ∉ elems s → v.val < Usize.max →
    ∃ s', adapted.insert_adapted I s v = ok (true, s') ∧ Valid s' ∧
      elems s' = insert v.val (elems s) ∧ nbits s' = max (nbits s) (v.val + 1)

def insert_max_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ v : Usize, v.val = Usize.max → ∃ e, adapted.insert_adapted I s v = fail e

def truncate_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ e : Usize, ∃ s', adapted.truncate_adapted I s e = ok s' ∧ Valid s' ∧
      elems s' = (elems s).filter (· < e.val) ∧ nbits s' = min (nbits s) e.val ∧
      nblocks s' = (min (nbits s) e.val + 31) / 32 ∧
      (nbits s ≤ e.val → s' = s)

/-! ## C26–C30 iterators -/

def iter_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∃ it, adapted.iter_adapted I s = ok it ∧ IterR it (enum (elems s))

def union_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ it, adapted.union_adapted I a b = ok it ∧ TwoR it (enum (elems a ∪ elems b))

def intersection_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ it, adapted.intersection_adapted I a b = ok it ∧ InterR it (enum (elems a ∩ elems b))

def difference_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ it, adapted.difference_adapted I a b = ok it ∧ TwoR it (enum (elems a \ elems b))

def symmetric_difference_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ it, adapted.symmetric_difference_adapted I a b = ok it ∧
      TwoR it (enum (symmDiff (elems a) (elems b)))

/-- C27 for `Iter`: `next` yields the head of the represented list (or `None`
forever) and the new state represents the rest. -/
def iter_next_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : Iter) (r : List Nat), IterR it r →
    ∃ o it', adapted.BlockIterAdapted.next_adapted iterInst I it = ok (o, it') ∧ o.map (·.val) = r.head? ∧ IterR it' r.tail

def two_next_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : Two) (r : List Nat), TwoR it r →
    ∃ o it', adapted.BlockIterAdapted.next_adapted (twoInst I) I it = ok (o, it') ∧ o.map (·.val) = r.head? ∧ TwoR it' r.tail

def intersection_next_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : adapted.IntersectionAdapted U32)
    (r : List Nat), InterR it r →
    ∃ o it', adapted.IntersectionAdapted.next_adapted I it = ok (o, it') ∧ o.map (·.val) = r.head? ∧ InterR it' r.tail

/-- C29 `count`. -/
def iter_count_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : Iter) (r : List Nat), IterR it r →
    ∃ c, adapted.BlockIterAdapted.count_adapted iterInst I it = ok c ∧ c.val = r.length

def two_count_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : Two) (r : List Nat), TwoR it r →
    ∃ c, adapted.BlockIterAdapted.count_adapted (twoInst I) I it = ok c ∧ c.val = r.length

def intersection_count_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : adapted.IntersectionAdapted U32)
    (r : List Nat), InterR it r →
    ∃ c, adapted.IntersectionAdapted.count_adapted I it = ok c ∧ c.val = r.length

/-- C28 `size_hint` (premise P-SIZE in its state form `IterSize`). -/
def iter_size_hint_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : Iter) (r : List Nat), IterR it r →
    IterSize blocksRem it →
    ∃ lo hi, adapted.BlockIterAdapted.size_hint_adapted iterInst I it = ok (lo, hi) ∧
      lo.val ≤ r.length ∧ ∀ u, hi = some u → r.length ≤ u.val

def two_size_hint_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it : Two) (r : List Nat), TwoR it r →
    IterSize twoRem it →
    ∃ lo hi, adapted.BlockIterAdapted.size_hint_adapted (twoInst I) I it = ok (lo, hi) ∧
      lo.val ≤ r.length ∧ ∀ u, hi = some u → r.length ≤ u.val

def intersection_size_hint_spec : Prop :=
  ∀ (it : adapted.IntersectionAdapted U32) (r : List Nat), InterR it r →
    ∃ lo hi, adapted.IntersectionAdapted.size_hint_adapted it = ok (lo, hi) ∧
      lo.val ≤ r.length ∧ ∀ u, hi = some u → r.length ≤ u.val

/-- P-SIZE on the input sets establishes `IterSize` for the constructed
iterators, and `next` preserves it (so C28 applies to every reachable state). -/
def iter_size_reachable_spec : Prop :=
  (∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s → PSize s →
    ∀ it, adapted.iter_adapted I s = ok it → IterSize blocksRem it) ∧
  (∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it it' : Iter) o r,
    IterR it r → IterSize blocksRem it →
    adapted.BlockIterAdapted.next_adapted iterInst I it = ok (o, it') → IterSize blocksRem it')

def two_size_reachable_spec : Prop :=
  (∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    PSize a → PSize b → ∀ it,
    (adapted.union_adapted I a b = ok it ∨ adapted.difference_adapted I a b = ok it ∨
      adapted.symmetric_difference_adapted I a b = ok it) → IterSize twoRem it) ∧
  (∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (it it' : Two) o r,
    TwoR it r → IterSize twoRem it →
    adapted.BlockIterAdapted.next_adapted (twoInst I) I it = ok (o, it') → IterSize twoRem it')

/-- C30 derived `Clone` of the iterator types: the clone is the same state. -/
def iter_clone_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ it : Iter,
    adapted.BlockIterAdapted.Insts.CoreCloneClone.clone
      (adapted.BlocksAdapted.Insts.CoreCloneClone U32) I.coremarkerCopyInst.cloneInst it = ok it

def two_clone_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ it : Two,
    adapted.BlockIterAdapted.Insts.CoreCloneClone.clone
      (adapted.TwoBitPositionsAdapted.Insts.CoreCloneClone U32) I.coremarkerCopyInst.cloneInst it = ok it

def intersection_clone_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ it : adapted.IntersectionAdapted U32,
    adapted.IntersectionAdapted.Insts.CoreCloneClone.clone I.coremarkerCopyInst.cloneInst it = ok it

/-! ## C32 `clone_from`, C33 `Extend`/`FromIterator` (slice form) -/

def clone_from_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (d s : set.BitSet U32), Valid s →
    adapted.clone_from_adapted I d s = ok s

/-- `nbits` after inserting `xs` left to right. -/
def nbitsAfter (n : Nat) (xs : List Usize) : Nat := xs.foldl (fun m x => max m (x.val + 1)) n

def extend_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ xs : Slice Usize, (∀ x ∈ xs.val, x.val < Usize.max) →
    ∃ s', adapted.extend_adapted I s xs = ok s' ∧ Valid s' ∧
      elems s' = elems s ∪ (xs.val.map (·.val)).toFinset ∧ nbits s' = nbitsAfter (nbits s) xs.val

def extend_max_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (s : set.BitSet U32), Valid s →
    ∀ xs : Slice Usize, (∃ x ∈ xs.val, x.val = Usize.max) →
    ∃ e, adapted.extend_adapted I s xs = fail e

def from_iter_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I →
    ∀ xs : Slice Usize, (∀ x ∈ xs.val, x.val < Usize.max) →
    ∃ s', adapted.from_iter_adapted I xs = ok s' ∧ Valid s' ∧
      elems s' = (xs.val.map (·.val)).toFinset ∧ nbits s' = nbitsAfter 0 xs.val

/-! ## C34–C36 equality and order -/

def eq_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    adapted.eq_adapted I a b = ok (decide (elems a = elems b))

def cmp_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    adapted.cmp_adapted I a b = ok (lex (enum (elems a)) (enum (elems b)))

def partial_cmp_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    adapted.partial_cmp_adapted I a b = ok (some (lex (enum (elems a)) (enum (elems b))))

/-- Order laws of the `cmp` result (C35 derived obligations). -/
def cmp_laws_spec : Prop :=
  (∀ S T : Finset Nat, lex (enum S) (enum T) = .eq ↔ S = T) ∧
  (∀ S T : Finset Nat, lex (enum T) (enum S) = (lex (enum S) (enum T)).swap) ∧
  (∀ S T U : Finset Nat, lex (enum S) (enum T) = .lt → lex (enum T) (enum U) = .lt →
    lex (enum S) (enum U) = .lt)

end BitSetSpecs
