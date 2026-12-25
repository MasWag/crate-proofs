import Split6
import Minimum6
open Aeneas Aeneas.Std Result
noncomputable section
namespace Aggregate6

theorem blocks_minimum (ps : List Interval) (bs : List (List Aggregate6.Net))
    (ht : List.Forall₂ subnetTrace ps bs) (hg : ps.Pairwise gap)
    (cs : List Aggregate6.Net) (hp : ∀ n ∈ cs, n.prefix_len.val ≤ 128)
    (hc : ∀ a, unionOf cs a ↔ covers ps a) :
    bs.flatten.length ≤ cs.length := by
  induction ht generalizing cs with
  | nil => simp
  | @cons p xs ps bs h _ ih =>
    rw [List.pairwise_cons] at hg
    obtain ⟨l,r,hlen,hl,hr,hcl,hcr⟩ := split_cover p ps hg.1 cs hc
    have first := one_minimum p l (fun n hn => hp n (hl n hn)) hcl xs h
    have rest := ih hg.2 r (fun n hn => hp n (hr n hn)) hcr
    rw [List.flatten_cons, List.length_append]
    omega

def minimal (xs : List Aggregate6.Net) : Prop :=
  ∀ cs : List Aggregate6.Net, (∀ n ∈ cs, n.prefix_len.val ≤ 128) →
    (∀ a, unionOf cs a ↔ unionOf xs a) → xs.length ≤ cs.length

theorem aggregate_optimal (v : Nets) (hp : ∀ n ∈ v.val, n.prefix_len.val ≤ 128) :
    ∃ out, aggregate v = ok out ∧ canonical out.val ∧ out.val.Pairwise ordered ∧
      (∀ a, unionOf out.val a ↔ unionOf v.val a) ∧
      out.val.length ≤ v.val.length ∧ minimal out.val := by
  by_cases he : v.val = []
  · refine ⟨_,aggregate_empty v he,?_⟩
    simp [he,canonical,minimal]
  obtain ⟨w,_,hg,hc,_,hr⟩ := aggregate_union v he hp
  obtain ⟨bs,ht,hcan,ho,hu⟩ := all_blocks w.val hg
  have le := blocks_minimum w.val bs ht hg v.val hp (fun a => (hc a).symm)
  obtain ⟨out,hout,e⟩ := hr bs ht (le.trans v.property)
  refine ⟨out,hout,?_⟩
  rw [e]
  refine ⟨hcan,ho,fun a => (hu a).trans (hc a),le,?_⟩
  exact fun cs hv h => blocks_minimum w.val bs ht hg cs hv (fun a => (h a).trans (hu a))

end Aggregate6
