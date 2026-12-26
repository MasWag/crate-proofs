import Trace
open Aeneas Aeneas.Std Result bit_set BitSetModel
namespace BitSetProofs.Mut
abbrev zeros (I : bit_vec.BitBlock U32) :=
  core.iter.traits.iterator.IteratorTake (core.iter.traits.iterator.IteratorEnumerate
   (core.iter.sources.repeat.Repeat.Insts.CoreIterTraitsIteratorIterator I.coremarkerCopyInst.cloneInst))

theorem padding (I : bit_vec.BitBlock U32) (h : LawfulU32 I)
    (n k : Usize) (hc : k.val + n.val ≤ Usize.max) :
    ∃ ys, Trace (zeros I) ⟨⟨0#u32,k⟩,n⟩ ys ∧
      ys.map raw = (List.replicate n.val 0#u32).zipIdx k.val := by
  by_cases hz : n.val = 0
  · refine ⟨[], Trace.done ⟨⟨0#u32,k⟩,n⟩ ?_, by simp [hz]⟩
    change core.iter.adapters.take.IteratorTake.next _ _ = _
    simp [core.iter.adapters.take.IteratorTake.next,hz]
  obtain ⟨l,hl,hlv⟩ := uadd k 1#usize (by simp; omega)
  obtain ⟨m,hm,hmv⟩ := usub n 1#usize (by simp; omega)
  simp at hlv hmv
  obtain ⟨ys,hy,he⟩ := padding I h m l (by omega)
  refine ⟨(k,0#u32)::ys, Trace.cons ⟨⟨0#u32,l⟩,m⟩ ?_ hy, ?_⟩
  · change core.iter.adapters.take.IteratorTake.next _ _ = _
    simp [core.iter.adapters.take.IteratorTake.next,hz,hm,core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.iter.sources.repeat.Repeat.Insts.CoreIterTraitsIteratorIterator.next,hl,h.clone]
  · rw [show n.val = m.val + 1 by omega, List.replicate_succ]
    simp [raw,he,hlv]
termination_by n.val
decreasing_by have := one_val; omega

abbrev words (I : bit_vec.BitBlock U32) :=
  chain (core.iter.traits.iterator.IteratorEnumerate (bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator I))
    (skipping (zeros I))

theorem matched (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (a b : bit_vec.BitVec U32)
    (hle : b.storage.val.length ≤ a.storage.val.length) :
    ∃ x y ys, util.match_words I a b = ok (x,y) ∧ Trace (words I) y ys ∧
      ys.map raw = (b.storage.val ++ List.replicate (a.storage.val.length - b.storage.val.length) 0#u32).zipIdx := by
  let m := Slice.len (alloc.vec.Vec.deref b.storage)
  let n := Slice.len (alloc.vec.Vec.deref a.storage)
  have hm : m.val = b.storage.val.length := by unfold m; rw [slen_val,deref_val]
  have hn : n.val = a.storage.val.length := by unfold n; rw [slen_val,deref_val]
  have hnot : ¬ n < m := by scalar_tac
  obtain ⟨ys,hy,he⟩ := numbered (blocks I h b) 0#usize (by simp)
  unfold m n at hnot
  obtain ⟨zs,hz,hr⟩ := padding I h n 0#usize (by simp; scalar_tac)
  unfold util.match_words
  simp only [storage_eq,bind_ok,hnot,ite_false,bit_vec.BitVec.blocks,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
    core.iter.traits.iterator.Iterator.take.trait_default,core.iter.traits.iterator.Iterator.take.default,
    core.iter.traits.iterator.Iterator.skip.default,core.iter.traits.iterator.Iterator.chain.default,
    h.zero,core.iter.sources.repeat.repeat,core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  refine ⟨_,_,_,rfl,chained hy (skipped hz m),?_⟩
  rw [List.map_append,he,List.map_drop,hr,hm,hn,List.zipIdx_append]
  have split : List.replicate a.storage.val.length 0#u32 =
      List.replicate b.storage.val.length 0#u32 ++
      List.replicate (a.storage.val.length - b.storage.val.length) 0#u32 := by
    rw [← List.replicate_add, Nat.add_sub_of_le hle]
  rw [split,List.zipIdx_append]
  simp
