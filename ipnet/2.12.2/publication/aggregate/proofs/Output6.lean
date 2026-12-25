import Union6
import Proofs.IPv6SubnetActualTrace
open Aeneas Aeneas.Std Result CidrModel
noncomputable section
namespace Aggregate6
open IPv6SubnetActualTrace

def canonical (xs : List Aggregate6.Net) : Prop :=
  ∀ n ∈ xs, n.prefix_len.val ≤ 128 ∧
    lower 128 (ipv6Value n.addr) n.prefix_len.val = ipv6Value n.addr
def ordered (x y : Aggregate6.Net) : Prop :=
  upper 128 (ipv6Value x.addr) x.prefix_len.val + 1 ≤ ipv6Value y.addr

theorem unique_trace {s t u : State} {xs ys : List Aggregate6.Net}
    (a : ActualTrace s xs t) (b : ActualTrace s ys u) : xs = ys := by
  induction a generalizing ys u with
  | done s h =>
    cases b with
    | done => rfl
    | cons _ _ _ _ _ h' _ => rw [h] at h'; simp at h'
  | cons s s' _ n ns h _ ih =>
    cases b with
    | done _ h' => rw [h] at h'; simp at h'
    | cons _ _ _ _ _ h' ht =>
      rw [h] at h'
      simp at h'
      rcases h' with ⟨rfl,rfl⟩
      rw [ih ht]

theorem as_trace {s t : State} {xs : List Aggregate6.Net}
    (h : ActualTrace s xs t) : Aggregate6.Trace subnets s xs := by
  induction h with
  | done s hn => exact .done s s hn
  | cons s s' _ x xs hn _ ih => exact .cons s s' x xs hn ih

theorem one (p : Interval) :
    ∃ xs, subnetTrace p xs ∧ canonical xs ∧ xs.Pairwise ordered ∧
      ∀ a, unionOf xs a ↔ p.1.val ≤ a ∧ a ≤ p.2.val := by
  obtain ⟨lo, hlo, hl⟩ := AddressConversions.ipv6_from_u128_spec p.1
  obtain ⟨hi, hhi, hh⟩ := AddressConversions.ipv6_from_u128_spec p.2
  let s : State := ⟨lo,hi,0#u8⟩
  have hq : s.min_prefix_len.val ≤ 128 := by change 0 ≤ 128; decide
  obtain ⟨xs,_,ht,_,hu,hord,_,_⟩ := actual_trace_properties s hq
  obtain ⟨ys,_,hc,hy⟩ := actual_trace_canonical s hq
  obtain rfl := unique_trace ht hc
  refine ⟨xs,⟨lo,hi,hlo,hhi,as_trace ht⟩,fun n hn => (hy n hn).2,?_,?_⟩
  · rw [List.pairwise_map] at hord
    exact hord
  · intro a
    have h := hu a
    simp only [IPv6SubnetStep.remaining,s,hl,hh,RangeMath.mem_ofInclusive_iff] at h
    exact h.symm

theorem all_blocks (ps : List Interval) (hg : ps.Pairwise gap) :
    ∃ bs, List.Forall₂ subnetTrace ps bs ∧ canonical bs.flatten ∧
      bs.flatten.Pairwise ordered ∧ ∀ a, unionOf bs.flatten a ↔ covers ps a := by
  induction ps with
  | nil => exact ⟨[],.nil, by simp [canonical], by simp, by simp [unionOf,covers]⟩
  | cons p ps ih =>
    rw [List.pairwise_cons] at hg
    obtain ⟨xs,ht,hc,ho,hu⟩ := one p
    obtain ⟨bs,ht',hc',ho',hu'⟩ := ih hg.2
    refine ⟨xs::bs,.cons ht ht',?_,?_,?_⟩
    · rw [List.flatten_cons,canonical,List.forall_mem_append]
      exact ⟨hc,hc'⟩
    · rw [List.flatten_cons,List.pairwise_append]
      refine ⟨ho,ho',?_⟩
      intro x hx y hy
      have hx' := (hu _).mp ⟨x,hx,lower_le_upper _ _ _,le_rfl⟩
      obtain ⟨q,hq,hlo,_⟩ := (hu' (ipv6Value y.addr)).mp
        ⟨y,hy,lower_le_address _ _ _,address_le_upper _ _ _⟩
      have h := hg.1 q hq
      unfold ordered
      unfold gap at h
      omega
    · intro a
      have h := hu a
      have h' := hu' a
      unfold unionOf at h h'
      simp only [List.flatten_cons, unionOf,List.mem_append,or_and_right,
        exists_or,h,h',covers,List.mem_cons,exists_eq_left]

theorem aggregate_output (v : Nets) (hp : ∀ n ∈ v.val, n.prefix_len.val ≤ 128) :
    ∃ xs, canonical xs ∧ xs.Pairwise ordered ∧ (∀ a, unionOf xs a ↔ unionOf v.val a) ∧
      (xs.length ≤ Usize.max → ∃ out, aggregate v = ok out ∧ out.val = xs) := by
  by_cases he : v.val = []
  · exact ⟨[],by simp [canonical],by simp,by simp [he],
      fun _ => ⟨_,aggregate_empty v he,by simp⟩⟩
  obtain ⟨w,_,hg,hc,_,hr⟩ := aggregate_union v he hp
  obtain ⟨bs,ht,hcan,ho,hu⟩ := all_blocks w.val hg
  exact ⟨bs.flatten,hcan,ho,fun a => (hu a).trans (hc a),hr bs ht⟩

theorem span_bound (xs : List Aggregate6.Net) (lo hi : Nat) (hl : lo ≤ hi)
    (hc : xs.Pairwise ordered)
    (hh : ∀ n ∈ xs, lo ≤ ipv6Value n.addr ∧ ipv6Value n.addr < hi) :
    lo + xs.length ≤ hi := by
  induction xs generalizing lo with
  | nil => exact hl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hh
    rw [List.pairwise_cons] at hc
    have h := ih (ipv6Value x.addr + 1) hh.1.2 hc.2 (by
      intro y hy
      refine ⟨?_,(hh.2 y hy).2⟩
      exact le_trans (Nat.add_le_add_right (address_le_upper _ _ _) 1) (hc.1 y hy))
    rw [List.length_cons]
    omega

/-- The output must fit whenever the input union lies in a representable address span. -/
theorem aggregate_span (v : Nets) (hp : ∀ n ∈ v.val, n.prefix_len.val ≤ 128)
    (lo hi : Nat) (hl : lo ≤ hi) (hb : hi - lo ≤ Usize.max)
    (hr : ∀ a, unionOf v.val a → lo ≤ a ∧ a < hi) :
    ∃ out, aggregate v = ok out ∧ canonical out.val ∧ out.val.Pairwise ordered ∧
      ∀ a, unionOf out.val a ↔ unionOf v.val a := by
  obtain ⟨xs,hc,ho,hu,hs⟩ := aggregate_output v hp
  have h := span_bound xs lo hi hl ho (by
    intro n hn
    exact hr _ ((hu _).mp ⟨n,hn,lower_le_address _ _ _,address_le_upper _ _ _⟩))
  obtain ⟨out,he,hv⟩ := hs (by omega)
  exact ⟨out,he,by rw [hv]; exact ⟨hc,ho,hu⟩⟩

end Aggregate6
