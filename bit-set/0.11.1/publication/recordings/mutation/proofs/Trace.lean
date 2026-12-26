import Grow
open Aeneas Aeneas.Std Result bit_set
namespace BitSetProofs.Mut
open BitSetModel

variable {I J X Y F : Type}
abbrev Iterator := core.iter.traits.iterator.Iterator

/-- The exact finite list up to the first None, including termination. -/
inductive Trace (it : Iterator I X) : I → List X → Prop where
  | done {i} (j) : it.next i = ok (none,j) → Trace it i []
  | cons {i x xs} (j) : it.next i = ok (some x,j) → Trace it j xs → Trace it i (x::xs)

variable {it : Iterator I X} {i : I} {xs : List X}
theorem advance (hx : Trace it i xs) (n : Nat) :
    ∃ j, nth it i n = ok ((xs.drop n).head?,j) ∧
      (xs.drop n ≠ [] → Trace it j (xs.drop n).tail) := by
  induction n generalizing i xs with
  | zero =>
    cases hx with
    | done j h => exact ⟨j, h, by simp⟩
    | cons j h t => exact ⟨j, h, fun _ => t⟩
  | succ n ih =>
    cases hx with
    | done j h => exact ⟨j, by simp [nth, h], by simp⟩
    | cons j h t => simpa [nth, h] using ih t

abbrev skipping (it : Iterator I X) :=
  core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator it

theorem skipped (hx : Trace it i xs) (n : Usize) :
    Trace (skipping it) ⟨i,n⟩ (xs.drop n.val) := by
  generalize he : xs.drop n.val = ys
  induction ys generalizing i n xs with
  | nil =>
    obtain ⟨j,h,_⟩ := advance hx n.val
    rw [he] at h
    apply Trace.done ⟨j,0#usize⟩
    change core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next, h]
  | cons x ys ih =>
    obtain ⟨j,h,t⟩ := advance hx n.val
    rw [he] at h t
    refine Trace.cons ⟨j,0#usize⟩ ?_ (ih (t (by simp)) _ (by simp))
    change core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next, h]

theorem blocks (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (v : bit_vec.BitVec U32) :
    Trace (bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator I)
      ⟨⟨alloc.vec.Vec.deref v.storage,0⟩⟩ v.storage.val := by
  suffices ∀ (s : Slice U32) xs (i : Nat), s.val.drop i = xs →
      Trace (bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator I) ⟨⟨s,i⟩⟩ xs from
    this _ _ _ (by simp [alloc.vec.Vec.deref])
  intro s xs i hd
  induction xs generalizing i with
  | nil =>
    have hi := Nat.not_lt.mpr (List.drop_eq_nil_iff.mp hd)
    apply Trace.done ⟨⟨s,i⟩⟩
    change bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next, hi,
      core.slice.iter.IteratorSliceIter.next, core.option.OptionShared0T.cloned]
  | cons x xs ih =>
    have hi : i < s.val.length := by
      have he := congrArg List.length hd
      simp at he
      omega
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hd
    refine Trace.cons ⟨⟨s,i+1⟩⟩ ?_ (ih _ hd.2)
    change bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next, hi,
      core.slice.iter.IteratorSliceIter.next, core.option.OptionShared0T.cloned, h.clone]
    exact hd.1

abbrev chain (p : Iterator I X) (q : Iterator J X) :
    Iterator (core.iter.adapters.chain.Chain I J) X :=
  { next := core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next p q }

theorem chained {jt : Iterator J X} {j : J} {ys : List X} (hx : Trace it i xs)
    (hy : Trace jt j ys) : Trace (chain it jt) ⟨some i,j⟩ (xs ++ ys) := by
  induction hx with
  | done a ha =>
    rw [List.nil_append]
    suffices ∀ b, (∀ u, b = some u → it.next u = ok (none,a)) →
        Trace (chain it jt) ⟨b,j⟩ ys from this _ (by simp [ha])
    induction hy with
    | done c hc =>
      intro b hb
      apply Trace.done ⟨none,c⟩
      cases b with
      | none => simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,hc]
      | some u => simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,hb u rfl,hc]
    | cons c hc _ ih =>
      intro b hb
      refine Trace.cons ⟨none,c⟩ ?_ (ih none (by simp))
      cases b with
      | none => simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,hc]
      | some u => simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,hb u rfl,hc]
  | cons a ha _ ih =>
    rw [List.cons_append]
    refine Trace.cons ⟨some a,j⟩ ?_ ih
    simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,ha]

def raw (p : Usize × U32) := (p.2,p.1.val)

theorem numbered {e : Iterator I U32} {xs : List U32} (hx : Trace e i xs)
    (k : Usize) (hc : k.val + xs.length ≤ Usize.max) :
    ∃ ys, Trace (core.iter.traits.iterator.IteratorEnumerate e) ⟨i,k⟩ ys ∧
      ys.map raw = xs.zipIdx k.val := by
  induction hx generalizing k with
  | done j h =>
    refine ⟨[], Trace.done ⟨j,k⟩ ?_, by simp⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,h]
  | @cons i x xs j h _ ih =>
    simp only [List.length_cons] at hc
    obtain ⟨l,hl,hlv⟩ := uadd k 1#usize (by simp; omega)
    simp at hlv
    obtain ⟨ys,hy,he⟩ := ih l (by omega)
    refine ⟨(k,x)::ys, Trace.cons ⟨j,l⟩ ?_ hy, by simp [raw,he,hlv]⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,h,hl]
