import Trace
import Trace6
open Aeneas Aeneas.Std Result ControlFlow
noncomputable section
namespace Tagged
abbrev Net := ipnet.ipnet.IpNet
abbrev V4 := ipnet.ipnet.Ipv4Net
abbrev V6 := ipnet.ipnet.Ipv6Net
abbrev Vec := alloc.vec.Vec
abbrev part := ipnet.ipnet.IpNet.aggregate_loop
def get4 : Net → Option V4
  | .V4 x => some x
  | .V6 _ => none
def get6 : Net → Option V6
  | .V4 _ => none
  | .V6 x => some x

theorem push {T : Type} (v : Vec T) (x : T) (h : v.val.length < Usize.max) :
    ∃ w, v.push x = ok w ∧ w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  simp only [show v.val.length + 1 ≤ Usize.max from h, decide_true, Bool.or_true, _root_.dite_true]
  exact ⟨_, rfl, by simp⟩

theorem partition (s : Slice Net) (i : Nat) (xs : List Net) (a : Vec V4) (b : Vec V6)
    (hi : s.val.drop i = xs) (ha : a.val.length ≤ i) (hb : b.val.length ≤ i) :
    ∃ u v, part ⟨s,i⟩ a b = ok (u,v) ∧ u.val = a.val ++ xs.filterMap get4 ∧
      v.val = b.val ++ xs.filterMap get6 := by
  induction xs generalizing a b i with
  | nil =>
    have hn : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Net) =
        ok (none,⟨s,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr (List.drop_eq_nil_iff.mp hi)]
    refine ⟨a,b,?_,by simp,by simp⟩
    unfold part ipnet.ipnet.IpNet.aggregate_loop
    rw [loop.eq_1]
    simp only [ipnet.ipnet.IpNet.aggregate_loop.body, hn, bind_ok, Aeneas.Std.uncurry]
  | cons x xs ih =>
    have h : i < s.val.length := by
      by_contra! ht
      rw [List.drop_eq_nil_iff.mpr ht] at hi
      contradiction
    rw [List.drop_eq_getElem_cons h] at hi
    obtain ⟨hx,ht⟩ := List.cons.inj hi
    have hn : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Net) =
        ok (some x,⟨s,i+1⟩) := by
      subst x
      simp [core.slice.iter.IteratorSliceIter.next,h]
      rfl
    have hmax := s.property
    cases x with
    | V4 x =>
      obtain ⟨a',ha',he⟩ := push a x (by omega)
      obtain ⟨u,v,huv,hu,hv⟩ := ih (i+1) a' b ht (by simp [he];omega) (by omega)
      refine ⟨u,v,?_,by simp [hu,he,get4],by simp [hv,List.filterMap_cons,get6]⟩
      unfold part ipnet.ipnet.IpNet.aggregate_loop
      rw [loop.eq_1]
      simp only [ipnet.ipnet.IpNet.aggregate_loop.body, hn, bind_ok, Aeneas.Std.uncurry, ha']
      exact huv
    | V6 x =>
      obtain ⟨b',hb',he⟩ := push b x (by omega)
      obtain ⟨u,v,huv,hu,hv⟩ := ih (i+1) a b' ht (by omega) (by simp [he];omega)
      refine ⟨u,v,?_,by simp [hu,List.filterMap_cons,get4],by simp [hv,he,get6]⟩
      unfold part ipnet.ipnet.IpNet.aggregate_loop
      rw [loop.eq_1]
      simp only [ipnet.ipnet.IpNet.aggregate_loop.body, hn, bind_ok, Aeneas.Std.uncurry, hb']
      exact huv

theorem partition_start (v : Vec Net) :
    ∃ it a b, ipnet.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      alloc.alloc.Global v = ok it ∧
      part it (alloc.vec.Vec.new V4) (alloc.vec.Vec.new V6) = ok (a,b) ∧
      a.val = v.val.filterMap get4 ∧ b.val = v.val.filterMap get6 := by
  obtain ⟨a,b,hab,ha,hb⟩ := partition v.slice 0 v.val (alloc.vec.Vec.new V4)
    (alloc.vec.Vec.new V6) (by rw [List.drop_zero]; rfl) (by simp) (by simp)
  exact ⟨_,a,b,rfl,hab,by simpa using ha,by simpa using hb⟩
end Tagged
