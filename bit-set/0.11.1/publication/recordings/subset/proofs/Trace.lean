import Fresh.Funs
open Aeneas Aeneas.Std Result bit_set
namespace SubsetProofs

variable {I J X Y F : Type}
abbrev Iterator := core.iter.traits.iterator.Iterator

/-- The exact finite list up to the first None, including termination. -/
inductive Trace (it : Iterator I X) : I → List X → Prop where
  | done {i} (j) : it.next i = ok (none,j) → Trace it i []
  | cons {i x xs} (j) : it.next i = ok (some x,j) → Trace it j xs → Trace it i (x::xs)

variable {it : Iterator I X} {i : I} {xs : List X}

theorem zipped {jt : Iterator J Y} {j : J} {ys : List Y} (hx : Trace it i xs)
    (hy : Trace jt j ys) :
    Trace (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair it jt)
      ⟨i,j⟩ (xs.zip ys) := by
  induction hx generalizing j ys with
  | done a ha =>
    rw [List.zip_nil_left]
    apply Trace.done ⟨a,j⟩
    change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, ha]
  | cons a ha _ ih =>
    cases hy with
    | done b hb =>
      rw [List.zip_nil_right]
      apply Trace.done ⟨a,b⟩
      change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, ha, hb]
    | cons b hb ht =>
      rw [List.zip_cons_cons]
      refine Trace.cons ⟨a,b⟩ ?_ (ih ht)
      change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _
      simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next, ha, hb]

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

theorem tested (hx : Trace it i xs) (fn : core.ops.function.FnMut F X Bool)
    (f : F) (p : X → Prop) (hf : ∀ x, ∃ b, fn.call_mut f x = ok (b,f) ∧ (b = true ↔ p x)) :
    ∃ b j, core.iter.traits.iterator.Iterator.all.default it fn i f = ok (b,j) ∧
      (b = true ↔ ∀ x ∈ xs, p x) := by
  induction hx with
  | done j h =>
    exact ⟨true,j,by rw [core.iter.traits.iterator.Iterator.all.default.eq_1,h]; simp, by simp⟩
  | @cons i x xs j h _ ih =>
    obtain ⟨b,hb,hp⟩ := hf x
    rw [core.iter.traits.iterator.Iterator.all.default.eq_1, h]
    cases b
    · exact ⟨false,j,by simp [hb],by simp [← hp]⟩
    · obtain ⟨v,k,hv,hq⟩ := ih
      exact ⟨v,k,by simp [hb,hv], by simp [← hp, hq]⟩
end SubsetProofs
