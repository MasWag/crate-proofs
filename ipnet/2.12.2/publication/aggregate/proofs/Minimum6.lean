import Output6
import Proofs.SubnetMinimumActual

open Aeneas Aeneas.Std Result CidrModel
noncomputable section
namespace Aggregate6

/-- The exact block list emitted by the subnet iterator has minimum size,
even when candidate networks carry host bits or are duplicated. -/
theorem one_minimum (p : Interval) (cs : List Aggregate6.Net)
    (hp : ∀ n ∈ cs, n.prefix_len.val ≤ 128)
    (hc : ∀ a, unionOf cs a ↔ p.1.val ≤ a ∧ a ≤ p.2.val)
    (xs : List Aggregate6.Net) (ht : subnetTrace p xs) : xs.length ≤ cs.length := by
  obtain ⟨lo,hi,hlo,hhi,htrace⟩ := ht
  have addr_value (x : U128) (a : ipnet.core.net.ip_addr.Ipv6Addr)
      (hx : addr x = ok a) : ipv6Value a = x.val := by
    obtain ⟨b,hb,hv⟩ := AddressConversions.ipv6_from_u128_spec x
    have he : ok a = ok b := hx.symm.trans hb
    rw [Result.ok_injective he]
    exact hv
  let s : IPv6SubnetActualTrace.State := ⟨lo,hi,0#u8⟩
  obtain ⟨ys,_,hy,hmin⟩ := SubnetMinimumActual.ipv6_actual_trace_minimum s
    (by change 0 ≤ 128; decide)
  have hxy := (collect_trace subnets s xs [] htrace).symm.trans
    (collect_trace subnets s ys [] (as_trace hy))
  have he : xs = ys := by simpa using Result.ok_injective hxy
  rw [he]
  let normalize (n : Aggregate6.Net) :=
    (lower 128 (ipv6Value n.addr) n.prefix_len.val, n.prefix_len.val)
  have hvalid : ∀ c ∈ cs.map normalize, SubnetMinimumMath.Candidate 128 s.min_prefix_len.val c := by
    intro c h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.zero_le _, hp n hn, lt_of_le_of_lt (lower_le_address _ _ _) (ipv6Value_bound n.addr),
      lower_normalize _ _ _⟩
  have hcover : ∀ a, RangeMath.mem (IPv6SubnetStep.remaining s) a ↔
      ∃ c ∈ cs.map normalize, member 128 c.1 c.2 a := by
    intro a
    simp only [IPv6SubnetStep.remaining, s, addr_value _ _ hlo, addr_value _ _ hhi,
      RangeMath.mem_ofInclusive_iff, ← hc, unionOf]
    constructor
    · rintro ⟨n,hn,ha⟩
      exact ⟨normalize n, List.mem_map.mpr ⟨n,hn,rfl⟩, (member_normalize _ _ _ _).mpr ha⟩
    · rintro ⟨c,hc',ha⟩
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hc'
      exact ⟨n,hn,(member_normalize _ _ _ _).mp ha⟩
  simpa using hmin _ hvalid hcover

end Aggregate6
