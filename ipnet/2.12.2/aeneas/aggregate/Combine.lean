import Optimal
import Optimal6
import Tagged
open Aeneas Aeneas.Std Result
open Aggregate (Trace collect_trace)
noncomputable section
namespace Tagged

abbrev iter := core.iter.traits.iterator.IteratorVecIntoIter
abbrev maps {T : Type} (fn : core.ops.function.FnMut (T → Result Net) T Net) :=
  ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (iter T) fn

theorem vec_trace {T : Type} (v : Vec T) (xs : List T) (he : v.val = xs) :
    Trace (iter T) v xs := by
  induction xs generalizing v with
  | nil =>
    apply Trace.done _ v
    change alloc.vec.into_iter.IteratorIntoIter.next v = _
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rfl
    rename_i h
    rw [he] at h
    contradiction
  | cons x xs ih =>
    have hn : ∃ w, alloc.vec.into_iter.IteratorIntoIter.next v = ok (some x,w) ∧
        (w : Vec T).val = xs := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i h; rw [he] at h; contradiction
      rename_i a rest h
      rw [he] at h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩
    obtain ⟨w,h,hw⟩ := hn
    exact .cons _ _ _ _ h (ih w hw)

theorem tag_trace {T : Type} (fn : core.ops.function.FnMut (T → Result Net) T Net)
    (f : T → Result Net) (tag : T → Net) (hf : ∀ x, fn.call_mut f x = ok (tag x,f))
    (v : alloc.vec.into_iter.IntoIter T) (xs : List T) (ht : Trace (iter T) v xs) :
    Trace (maps fn) ⟨v,f⟩ (xs.map tag) := by
  induction ht with
  | done i j h =>
    change alloc.vec.into_iter.IteratorIntoIter.next i = ok (none,j) at h
    apply Trace.done _ ⟨j,f⟩
    change ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _
    simp only [ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      h, bind_ok, Aeneas.Std.uncurry]
  | cons i j x xs h _ ih =>
    change alloc.vec.into_iter.IteratorIntoIter.next i = ok (some x,j) at h
    refine .cons _ _ _ _ ?_ ih
    change ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _
    simp only [ipnet.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      h, hf, bind_ok, Aeneas.Std.uncurry]

theorem tag_collect {T : Type} (fn : core.ops.function.FnMut (T → Result Net) T Net)
    (f : T → Result Net) (tag : T → Net) (hf : ∀ x, fn.call_mut f x = ok (tag x,f))
    (v : Vec T) :
    ∃ w, core.iter.traits.iterator.Iterator.collect.default (maps fn)
      (core.iter.traits.collect.FromIteratorVec Net) ⟨v,f⟩ = ok w ∧ w.val = v.val.map tag := by
  have ht := tag_trace fn f tag hf v v.val (vec_trace v v.val rfl)
  have hb : (v.val.map tag).length ≤ Usize.max := by simp
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    bind_ok, collect_trace _ _ _ [] ht, List.reverse_nil, List.nil_append, hb, _root_.dite_true]
  exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩

theorem append_vec (v w : Vec Net) (hb : (v.val ++ w.val).length ≤ Usize.max) :
    ∃ out, ipnet.alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
      (core.iter.traits.collect.IntoIteratorVec Net) v w = ok out ∧ out.val = v.val ++ w.val := by
  have ht := vec_trace w w.val rfl
  exact Aggregate.extend_trace (iter Net) w w.val v ht hb

theorem aggregate_order (v : Vec Net) (xs : Vec V4) (ys : Vec V6)
    (h4 : ∀ a : Vec V4, a.val = v.val.filterMap get4 →
      ipnet.ipnet.Ipv4Net.aggregate a = ok xs)
    (h6 : ∀ b : Vec V6, b.val = v.val.filterMap get6 →
      ipnet.ipnet.Ipv6Net.aggregate b = ok ys)
    (hb : xs.val.length + ys.val.length ≤ Usize.max) :
    ∃ out, ipnet.ipnet.IpNet.aggregate v = ok out ∧
      out.val = xs.val.map ipnet.ipnet.IpNet.V4 ++ ys.val.map ipnet.ipnet.IpNet.V6 := by
  obtain ⟨it,a,b,hi,hp,ha,hb'⟩ := partition_start v
  obtain ⟨s,hs,es⟩ := tag_collect ipnet.P.Insts.CoreOpsFunctionFnMutTupleIpv4NetIpNet
    ipnet.ipnet.IpNet.V4.constructor ipnet.ipnet.IpNet.V4
    (by intro x; simp [ipnet.P.Insts.CoreOpsFunctionFnMutTupleIpv4NetIpNet.call_mut,
      ipnet.ipnet.IpNet.V4.constructor]) xs
  obtain ⟨t,ht,et⟩ := tag_collect ipnet.P.Insts.CoreOpsFunctionFnMutTupleIpv6NetIpNet
    ipnet.ipnet.IpNet.V6.constructor ipnet.ipnet.IpNet.V6
    (by intro x; simp [ipnet.P.Insts.CoreOpsFunctionFnMutTupleIpv6NetIpNet.call_mut,
      ipnet.ipnet.IpNet.V6.constructor]) ys
  obtain ⟨r,hr,er⟩ := append_vec (alloc.vec.Vec.new Net) s (by simp)
  obtain ⟨out,ho,eo⟩ := append_vec r t (by simpa [er,es,et] using hb)
  refine ⟨out,?_,by simp [eo,er,es,et]⟩
  unfold ipnet.ipnet.IpNet.aggregate
  unfold part at hp
  simp only [hi, bind_ok, hp, Aeneas.Std.uncurry, h4 a ha, h6 b hb']
  unfold maps iter at hs ht
  simp only [alloc.vec.IntoIteratorVec.into_iter, ipnet.core.iter.traits.iterator.Iterator.map.default,
    bind_ok]
  erw [bind_ok, hs, bind_ok, hr, bind_ok, bind_ok, ht, bind_ok, ho]

theorem aggregate_output (v : Vec Net)
    (hp : ∀ n ∈ v.val.filterMap get4, n.prefix_len.val ≤ 32)
    (hq : ∀ n ∈ v.val.filterMap get6, n.prefix_len.val ≤ 128) :
    ∃ xs ys, Aggregate.canonical xs ∧ Aggregate6.canonical ys ∧
      xs.Pairwise Aggregate.ordered ∧ ys.Pairwise Aggregate6.ordered ∧
      (∀ a, Aggregate.unionOf xs a ↔ Aggregate.unionOf (v.val.filterMap get4) a) ∧
      (∀ a, Aggregate6.unionOf ys a ↔ Aggregate6.unionOf (v.val.filterMap get6) a) ∧
      (xs.length + ys.length ≤ Usize.max →
        ∃ out, ipnet.ipnet.IpNet.aggregate v = ok out ∧
          out.val = xs.map ipnet.ipnet.IpNet.V4 ++ ys.map ipnet.ipnet.IpNet.V6) := by
  obtain ⟨_,a,b,_,_,ha,hb⟩ := partition_start v
  rw [← ha] at hp
  rw [← hb] at hq
  obtain ⟨xs,c4,o4,u4,r4⟩ := Aggregate.aggregate_output a hp
  obtain ⟨ys,c6,o6,u6,r6⟩ := Aggregate6.aggregate_output b hq
  rw [ha] at u4
  rw [hb] at u6
  refine ⟨xs,ys,c4,c6,o4,o6,u4,u6,?_⟩
  intro hlen
  obtain ⟨x,hx,ex⟩ := r4 (by omega)
  obtain ⟨y,hy,ey⟩ := r6 (by omega)
  obtain ⟨out,hout,eout⟩ := aggregate_order v x y
    (fun z hz => by rw [alloc.vec.Vec.ext z a (hz.trans ha.symm)]; exact hx)
    (fun z hz => by rw [alloc.vec.Vec.ext z b (hz.trans hb.symm)]; exact hy)
    (by rw [ex,ey]; exact hlen)
  exact ⟨out,hout,by rw [eout,ex,ey]⟩


theorem count_parts (ns : List Net) :
    (ns.filterMap get4).length + (ns.filterMap get6).length = ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases n <;> simp [List.filterMap_cons,get4,get6] <;> omega

def valid (ns : List Net) : Prop :=
  (∀ n ∈ ns.filterMap get4, n.prefix_len.val ≤ 32) ∧
  (∀ n ∈ ns.filterMap get6, n.prefix_len.val ≤ 128)

def sameUnion (cs ns : List Net) : Prop :=
  (∀ a, Aggregate.unionOf (cs.filterMap get4) a ↔ Aggregate.unionOf (ns.filterMap get4) a) ∧
  (∀ a, Aggregate6.unionOf (cs.filterMap get6) a ↔ Aggregate6.unionOf (ns.filterMap get6) a)

theorem aggregate_optimal (v : Vec Net) (hp : valid v.val) :
    ∃ out xs ys, ipnet.ipnet.IpNet.aggregate v = ok out ∧
      out.val = xs.map ipnet.ipnet.IpNet.V4 ++ ys.map ipnet.ipnet.IpNet.V6 ∧
      Aggregate.canonical xs ∧ Aggregate6.canonical ys ∧
      xs.Pairwise Aggregate.ordered ∧ ys.Pairwise Aggregate6.ordered ∧
      sameUnion out.val v.val ∧ out.val.length ≤ v.val.length ∧
      ∀ cs, valid cs → sameUnion cs v.val → out.val.length ≤ cs.length := by
  obtain ⟨_,a,b,_,_,ha,hb⟩ := partition_start v
  obtain ⟨h4,h6⟩ := hp
  rw [← ha] at h4
  rw [← hb] at h6
  obtain ⟨x,hx,c4,o4,u4,l4,m4⟩ := Aggregate.aggregate_optimal a h4
  obtain ⟨y,hy,c6,o6,u6,l6,m6⟩ := Aggregate6.aggregate_optimal b h6
  rw [ha] at u4 l4
  rw [hb] at u6 l6
  have hlen := (Nat.add_le_add l4 l6).trans_eq (count_parts v.val)
  obtain ⟨out,hout,eout⟩ := aggregate_order v x y
    (fun z hz => by rw [alloc.vec.Vec.ext z a (hz.trans ha.symm)]; exact hx)
    (fun z hz => by rw [alloc.vec.Vec.ext z b (hz.trans hb.symm)]; exact hy)
    (hlen.trans v.property)
  have len : out.val.length = x.val.length + y.val.length := by simp [eout]
  refine ⟨out,x.val,y.val,hout,eout,c4,c6,o4,o6,?_,len.trans_le hlen,?_⟩
  · simp [sameUnion,eout,List.filterMap_map,Function.comp_def,get4,get6]
    exact ⟨u4,u6⟩
  · rintro cs ⟨p,q⟩ ⟨s,t⟩
    rw [len,← count_parts cs]
    exact Nat.add_le_add (m4 _ p (fun a => (s a).trans (u4 a).symm))
      (m6 _ q (fun a => (t a).trans (u6 a).symm))

end Tagged
