import Output
import Proofs.SubnetMinimumActual

open Aeneas Aeneas.Std Result CidrModel
noncomputable section
namespace Aggregate

/-- The exact block list emitted by the subnet iterator has minimum size,
even when candidate networks carry host bits or are duplicated. -/
theorem one_minimum (p : Interval) (cs : List Aggregate.Net)
    (hp : ∀ n ∈ cs, n.prefix_len.val ≤ 32)
    (hc : ∀ a, unionOf cs a ↔ p.1.val ≤ a ∧ a ≤ p.2.val)
    (xs : List Aggregate.Net) (ht : subnetTrace p xs) : xs.length ≤ cs.length := by
  obtain ⟨lo,hi,hlo,hhi,htrace⟩ := ht
  have addr_value (x : U32) (a : ipnet.core.net.ip_addr.Ipv4Addr)
      (hx : addr x = ok a) : ipv4Value a = x.val := by
    obtain ⟨b,hb,hv⟩ := AddressConversions.ipv4_from_u32_spec x
    have he : ok a = ok b := hx.symm.trans hb
    rw [Result.ok_injective he]
    exact hv
  let s : IPv4SubnetActualTrace.State := ⟨lo,hi,0#u8⟩
  obtain ⟨ys,_,hy,hmin⟩ := SubnetMinimumActual.ipv4_actual_trace_minimum s
    (by change 0 ≤ 32; decide)
  have hxy := (collect_trace subnets s xs [] htrace).symm.trans
    (collect_trace subnets s ys [] (as_trace hy))
  have he : xs = ys := by simpa using Result.ok_injective hxy
  rw [he]
  let normalize (n : Aggregate.Net) :=
    (lower 32 (ipv4Value n.addr) n.prefix_len.val, n.prefix_len.val)
  have hvalid : ∀ c ∈ cs.map normalize, SubnetMinimumMath.Candidate 32 s.min_prefix_len.val c := by
    intro c h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.zero_le _, hp n hn, lt_of_le_of_lt (lower_le_address _ _ _) (ipv4Value_bound n.addr),
      lower_normalize _ _ _⟩
  have hcover : ∀ a, RangeMath.mem (IPv4SubnetStep.remaining s) a ↔
      ∃ c ∈ cs.map normalize, member 32 c.1 c.2 a := by
    intro a
    simp only [IPv4SubnetStep.remaining, s, addr_value _ _ hlo, addr_value _ _ hhi,
      RangeMath.mem_ofInclusive_iff, ← hc, unionOf]
    constructor
    · rintro ⟨n,hn,ha⟩
      exact ⟨normalize n, List.mem_map.mpr ⟨n,hn,rfl⟩, (member_normalize _ _ _ _).mpr ha⟩
    · rintro ⟨c,hc',ha⟩
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hc'
      exact ⟨n,hn,(member_normalize _ _ _ _).mp ha⟩
  simpa using hmin _ hvalid hcover

end Aggregate
