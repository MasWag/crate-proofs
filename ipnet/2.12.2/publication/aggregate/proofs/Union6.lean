import Trace6
import Proofs.Arithmetic

open Aeneas Aeneas.Std Result CidrModel
noncomputable section
namespace Aggregate6

def unionOf (xs : List Net) (a : Nat) : Prop :=
  ∃ n ∈ xs, member 128 (ipv6Value n.addr) n.prefix_len.val a

theorem intervals (xs : List Net) (hp : ∀ n ∈ xs, n.prefix_len.val ≤ 128) :
    ∃ ps, List.Forall₂ mapsTo xs ps ∧ valid ps ∧ ∀ a, covers ps a ↔ unionOf xs a := by
  induction xs with
  | nil => exact ⟨[], .nil, by simp [valid], by simp [covers, unionOf]⟩
  | cons n xs ih =>
    rw [List.forall_mem_cons] at hp
    obtain ⟨ps,hm,hv,hc⟩ := ih hp.2
    obtain ⟨lo,hlo,hl⟩ := ipnet.ipv6_network_nat_spec n hp.1
    obtain ⟨hi,hhi,hh⟩ := ipnet.ipv6_broadcast_nat_spec n hp.1
    obtain ⟨l,hl',hlv⟩ := AddressConversions.ipv6_into_u128_spec lo
    obtain ⟨u,hu',huv⟩ := AddressConversions.ipv6_into_u128_spec hi
    refine ⟨(l,u)::ps, .cons ?_ hm, ?_, ?_⟩
    · simp only [mapsTo,
        ipnet.ipnet.Ipv6Net.aggregate.closure.Insts.CoreOpsFunctionFnMutTupleShared0Ipv6NetPairU128U128.call_mut,
        hlo,hhi,hl',hu',bind_ok]
    · rw [valid, List.forall_mem_cons]
      exact ⟨by rw [hlv,huv,hl,hh]; exact lower_le_upper _ _ _, hv⟩
    · intro a
      have he := hc a
      unfold covers unionOf at he
      simp only [covers, unionOf, List.mem_cons, or_and_right, exists_or, exists_eq_left,
        hlv, huv, hl, hh, he]
      rfl

theorem aggregate_union (v : Nets) (hne : v.val ≠ [])
    (hp : ∀ n ∈ v.val, n.prefix_len.val ≤ 128) :
    ∃ w : V, valid w.val ∧ w.val.Pairwise gap ∧ (∀ a, covers w.val a ↔ unionOf v.val a) ∧
      aggregate v = finish w (alloc.vec.Vec.new Net) ∧
      ∀ blocks, List.Forall₂ subnetTrace w.val blocks → blocks.flatten.length ≤ Usize.max →
        ∃ out, aggregate v = ok out ∧ out.val = blocks.flatten := by
  obtain ⟨ps,hm,hv,hc⟩ := intervals v.val hp
  obtain ⟨w,hw,hg,hu,he⟩ := aggregate_reduce v ps hne hm hv
  refine ⟨w,hw,hg,fun a => (hu a).trans (hc a),he,?_⟩
  intro blocks ht hb
  obtain ⟨out,ho,hv'⟩ := finish_trace w (alloc.vec.Vec.new Net) w.val blocks rfl ht
    (by simpa using hb)
  exact ⟨out,he.trans ho,by simpa using hv'⟩

end Aggregate6
