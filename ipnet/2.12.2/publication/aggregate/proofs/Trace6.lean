import Merge6

open Aeneas Aeneas.Std Result
noncomputable section
namespace Aggregate6
abbrev Net := ipnet.ipnet.Ipv6Net
abbrev Nets := alloc.vec.Vec Net
abbrev aggregate := ipnet.ipnet.Ipv6Net.aggregate
abbrev fn := ipnet.ipnet.Ipv6Net.aggregate.closure.Insts.CoreOpsFunctionFnMutTupleShared0Ipv6NetPairU128U128
abbrev maps := ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (core.iter.traits.iterator.IteratorSliceIter Net) fn
def mapsTo (n : Net) (p : Interval) : Prop := fn.call_mut () n = ok (p,())

inductive Trace {I T : Type} (it : core.iter.traits.iterator.Iterator I T) :
    I → List T → Prop where
  | done (i j : I) (hn : it.next i = ok (none,j)) : Trace it i []
  | cons (i j : I) (x : T) (xs : List T) (hn : it.next i = ok (some x,j))
      (ht : Trace it j xs) : Trace it i (x :: xs)

theorem collect_trace {I T : Type} (it : core.iter.traits.iterator.Iterator I T)
    (i : I) (xs acc : List T) (ht : Trace it i xs) :
    alloc.vec.FromIteratorVec.iterToList it i acc = ok (acc.reverse ++ xs) := by
  induction ht generalizing acc with
  | done i j hn =>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hn]
    simp [Aeneas.Std.uncurry]
  | cons i j x xs hn _ ih =>
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1, hn]
    simp [Aeneas.Std.uncurry, ih]

theorem extend_trace {I T : Type} (it : core.iter.traits.iterator.Iterator I T)
    (i : I) (xs : List T) (v : alloc.vec.Vec T) (ht : Trace it i xs)
    (hb : (v.val ++ xs).length ≤ Usize.max) :
    ∃ w, ipnet.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
      (core.iter.traits.collect.IntoIterator.Blanket it) v i = ok w ∧ w.val = v.val ++ xs := by
  unfold ipnet.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  simp only [
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok,
    collect_trace it i xs [] ht, List.reverse_nil, List.nil_append, hb, _root_.dite_true]
  exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩

theorem mapped (s : Slice Net) (i : Nat) (ps : List Interval)
    (h : List.Forall₂ mapsTo (s.val.drop i) ps) :
    Trace maps ⟨⟨s,i⟩,()⟩ ps := by
  induction ps generalizing i with
  | nil =>
    have hh : s.val.length ≤ i := List.drop_eq_nil_iff.mp (List.forall₂_nil_right_iff.mp h)
    apply Trace.done _ ⟨⟨s,i⟩,()⟩
    change ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _
    simp [ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next,
      Nat.not_lt.mpr hh, Aeneas.Std.uncurry]
  | cons x xs ih =>
    have hi : i < s.val.length := by
      have hh := h.length_eq
      simp at hh
      omega
    rw [List.drop_eq_getElem_cons hi, List.forall₂_cons] at h
    refine Trace.cons _ ⟨⟨s,i+1⟩,()⟩ _ _ ?_ (ih _ h.2)
    unfold mapsTo at h
    change ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _
    simp [ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next,
      hi, Aeneas.Std.uncurry]
    change Aeneas.Std.bind (fn.call_mut () s.val[i]) (fun pair =>
      ok (some pair.1, (⟨⟨s,i+1⟩,pair.2⟩ : core.iter.adapters.map.Map
        (core.slice.iter.Iter Net) ipnet.ipnet.Ipv6Net.aggregate.closure))) = _
    rw [h.1]
    simp

theorem collected (s : Slice Net) (ps : List Interval)
    (hm : List.Forall₂ mapsTo s.val ps) :
    ∃ v, core.iter.traits.iterator.Iterator.collect.default maps
      (core.iter.traits.collect.FromIteratorVec Interval) ⟨⟨s,0⟩,()⟩ = ok v ∧ v.val = ps := by
  have hlen : ps.length ≤ Usize.max := hm.length_eq ▸ s.property
  have ht := mapped s 0 ps (by simpa using hm)
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    bind_ok, collect_trace _ _ _ [] ht, List.reverse_nil, List.nil_append, hlen, _root_.dite_true]
  exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩

abbrev finish := ipnet.ipnet.Ipv6Net.aggregate_loop1

theorem aggregate_empty (v : Nets) (he : v.val = []) :
    aggregate v = ok (alloc.vec.Vec.new Net) := by
  have h : v.len = 0#usize := by scalar_tac
  simp only [aggregate, ipnet.ipnet.Ipv6Net.aggregate, ipnet.alloc.vec.Vec.is_empty, h,
    bind_ok, decide_true, ite_true]

theorem aggregate_reduce (v : Nets) (ps : List Interval) (hne : v.val ≠ [])
    (hm : List.Forall₂ mapsTo v.val ps) (hv : valid ps) :
    ∃ w : V, valid w.val ∧ w.val.Pairwise gap ∧ (∀ a, covers w.val a ↔ covers ps a) ∧
      aggregate v = finish w (alloc.vec.Vec.new Net) := by
  obtain ⟨intervals, hc, hi⟩ := collected v.slice ps hm
  obtain ⟨t, ht, hp, _, hs⟩ := sorted intervals.slice
  have hperm : t.val.Perm ps := hp.trans (by rw [← hi]; exact List.Perm.refl _)
  have hvalid : valid t.val := fun x hx => hv x (hperm.mem_iff.mp hx)
  obtain ⟨w,hw,hv',hg,hcov⟩ := merge_sorted (⟨t⟩ : V) (alloc.vec.Vec.new Interval)
    (by simp) hvalid hs
  refine ⟨w,hv',hg,fun a => (hcov a).trans ?_,?_⟩
  · change covers t.val a ↔ _
    simp only [covers, hperm.mem_iff]
  · have h : v.len ≠ 0#usize := by
      have := List.length_pos_iff.mpr hne
      scalar_tac
    have hd : v.deref = v.slice := by apply Slice.ext; simp [alloc.vec.Vec.deref]; rfl
    simp only [aggregate, ipnet.ipnet.Ipv6Net.aggregate, ipnet.alloc.vec.Vec.is_empty,
      h, decide_false, Bool.false_eq_true, ite_false, bind_ok, hd,
      core.slice.Slice.iter, ipnet.core.iter.traits.iterator.Iterator.map.default,
      Aeneas.Std.uncurry, Aeneas.Std.lift, alloc.vec.Vec.deref_mut,
      alloc.vec.Vec.with_capacity, alloc.vec.IntoIteratorVec.into_iter]
    erw [hc]
    simp only [bind_ok]
    erw [ht]
    simp only [bind_ok]
    unfold merge at hw
    erw [bind_ok, hw, bind_ok, bind_ok]

abbrev subnets := ipnet.ipnet.Ipv6Subnets.Insts.CoreIterTraitsIteratorIteratorIpv6Net
abbrev addr := core.convert.IntoFrom.into ipnet.core.net.ip_addr.Ipv6Addr.Insts.CoreConvertFromU128

def subnetTrace (p : Interval) (xs : List Net) : Prop :=
  ∃ a b, addr p.1 = ok a ∧ addr p.2 = ok b ∧ Trace subnets ⟨a,b,0#u8⟩ xs

theorem finish_trace (it : Iter) (v : Nets) (ps : List Interval) (blocks : List (List Net))
    (hi : (it : V).val = ps) (ht : List.Forall₂ subnetTrace ps blocks)
    (hb : (v.val ++ blocks.flatten).length ≤ Usize.max) :
    ∃ w, finish it v = ok w ∧ w.val = v.val ++ blocks.flatten := by
  induction ht generalizing it v with
  | nil =>
    have hn : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      rename_i h
      rw [hi] at h
      contradiction
    refine ⟨v, ?_, by simp⟩
    unfold finish ipnet.ipnet.Ipv6Net.aggregate_loop1
    rw [loop.eq_1]
    simp only [ipnet.ipnet.Ipv6Net.aggregate_loop1.body, hn, bind_ok, Aeneas.Std.uncurry]
  | @cons p xs ps bs h _ ih =>
    have hn : ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some p,it') ∧
        (it' : V).val = ps := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i h; rw [hi] at h; contradiction
      rename_i a rest h
      rw [hi] at h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩
    obtain ⟨it',hi',ht⟩ := hn
    obtain ⟨a,b,ha,hb',htr⟩ := h
    simp only [List.flatten_cons, List.length_append] at hb
    obtain ⟨v',hv,he⟩ := extend_trace _ _ _ v htr (by rw [List.length_append]; omega)
    obtain ⟨w,hw,hw'⟩ := ih it' v' ht (by simp only [he, List.length_append]; omega)
    refine ⟨w,?_,by rw [hw', he, List.flatten_cons,List.append_assoc]⟩
    unfold finish ipnet.ipnet.Ipv6Net.aggregate_loop1
    rw [loop.eq_1]
    unfold addr at ha hb'
    unfold subnets at hv
    simp only [ipnet.ipnet.Ipv6Net.aggregate_loop1.body, hi', bind_ok, Aeneas.Std.uncurry,
      ha, hb', ipnet.ipnet.Ipv6Subnets.new, hv]
    simpa only [finish, ipnet.ipnet.Ipv6Net.aggregate_loop1,
      ipnet.ipnet.Ipv6Net.aggregate_loop1.body, Aeneas.Std.uncurry,
      ipnet.ipnet.Ipv6Subnets.new, bind_ok] using hw

end Aggregate6
