import Ipnetwork

open Aeneas Aeneas.Std ipnetwork
namespace IpNetworkProofs

def hostCount (bits prefixLength : Nat) : Nat :=
  min (2 ^ bits - 1) (2 ^ (bits - prefixLength))

theorem ipv4_new_checked (addr : ipnetwork.core.net.ip_addr.Ipv4Addr) (p : U8) :
    ipv4.Ipv4Network.new_checked addr p =
      Result.ok (if p.val ≤ 32 then some ⟨addr, p⟩ else none) := by
  by_cases h : p.val ≤ 32
  · have hb : ¬ p > 32#u8 := by scalar_tac
    simp [ipv4.Ipv4Network.new_checked, ipv4.IPV4_BITS, h, hb]
  · have hb : p > 32#u8 := by scalar_tac
    simp [ipv4.Ipv4Network.new_checked, ipv4.IPV4_BITS, h, hb]

theorem ipv4_new (addr : ipnetwork.core.net.ip_addr.Ipv4Addr) (p : U8) :
    ipv4.Ipv4Network.new addr p =
      Result.ok (if p.val ≤ 32 then .Ok ⟨addr, p⟩ else .Err .InvalidPrefix) := by
  unfold ipv4.Ipv4Network.new
  rw [ipv4_new_checked]
  split <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]

theorem ipv4_ip (net : ipv4.Ipv4Network) : ipv4.Ipv4Network.ip net = Result.ok net.addr := rfl

theorem ipv4_prefix (net : ipv4.Ipv4Network) :
    ipv4.Ipv4Network.impl.prefix net = Result.ok net.prefix := rfl

theorem ipv4_size (net : ipv4.Ipv4Network) (valid : net.prefix.val ≤ 32) :
    ipv4.Ipv4Network.size net ⦃ result => result.val = hostCount 32 net.prefix.val ⦄ := by
  unfold ipv4.Ipv4Network.size
  step
  split
  · rename_i hz
    simp [hostCount, hz, core.num.U32.MAX]
    decide
  · rename_i hn
    have hp : net.prefix.val ≠ 0 := by scalar_tac
    have hpow : 2 ^ (32 - net.prefix.val) ≤ 2 ^ 32 - 1 := by
      have hlt : 32 - net.prefix.val < 32 := by omega
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      omega
    have hconst : ipv4.IPV4_BITS.val = 32 := by simp [ipv4.IPV4_BITS]
    step* <;> simp_all [hostCount, min_eq_right hpow, Nat.shiftLeft_eq,
      U32.size, U128.size, U32.numBits, U128.numBits, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpow)] <;> omega

theorem ipv6_new_checked (addr : ipnetwork.core.net.ip_addr.Ipv6Addr) (p : U8) :
    ipv6.Ipv6Network.new_checked addr p =
      Result.ok (if p.val ≤ 128 then some ⟨addr, p⟩ else none) := by
  by_cases h : p.val ≤ 128
  · have hb : ¬ p > 128#u8 := by scalar_tac
    simp [ipv6.Ipv6Network.new_checked, ipv6.IPV6_BITS, h, hb]
  · have hb : p > 128#u8 := by scalar_tac
    simp [ipv6.Ipv6Network.new_checked, ipv6.IPV6_BITS, h, hb]

theorem ipv6_new (addr : ipnetwork.core.net.ip_addr.Ipv6Addr) (p : U8) :
    ipv6.Ipv6Network.new addr p =
      Result.ok (if p.val ≤ 128 then .Ok ⟨addr, p⟩ else .Err .InvalidPrefix) := by
  unfold ipv6.Ipv6Network.new
  rw [ipv6_new_checked]
  split <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]

theorem ipv6_ip (net : ipv6.Ipv6Network) : ipv6.Ipv6Network.ip net = Result.ok net.addr := rfl

theorem ipv6_prefix (net : ipv6.Ipv6Network) :
    ipv6.Ipv6Network.impl.prefix net = Result.ok net.prefix := rfl

theorem ipv6_size (net : ipv6.Ipv6Network) (valid : net.prefix.val ≤ 128) :
    ipv6.Ipv6Network.size net ⦃ result => result.val = hostCount 128 net.prefix.val ⦄ := by
  have validScalar : net.prefix ≤ ipv6.IPV6_BITS := by
    simp only [ipv6.IPV6_BITS]; scalar_tac
  unfold ipv6.Ipv6Network.size
  step
  split
  · rename_i hz
    simp [hostCount, hz, core.num.U128.MAX]
    decide
  · rename_i hn
    have hp : net.prefix.val ≠ 0 := by scalar_tac
    have hpow : 2 ^ (128 - net.prefix.val) ≤ 2 ^ 128 - 1 := by
      have hlt : 128 - net.prefix.val < 128 := by omega
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      omega
    have hconst : ipv6.IPV6_BITS.val = 128 := by simp [ipv6.IPV6_BITS]
    step* <;> simp_all [hostCount, min_eq_right hpow, Nat.shiftLeft_eq,
      U32.size, U128.size, U32.numBits, U128.numBits, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hpow)] <;> omega

theorem ip_new (addr : ipnetwork.core.net.ip_addr.IpAddr) (p : U8) :
    IpNetwork.new addr p =
      Result.ok (match addr with
      | .V4 a => if p.val ≤ 32 then .Ok (.V4 ⟨a, p⟩) else .Err .InvalidPrefix
      | .V6 a => if p.val ≤ 128 then .Ok (.V6 ⟨a, p⟩) else .Err .InvalidPrefix) := by
  cases addr
  · simp only [IpNetwork.new, ipv4_new, Aeneas.Std.bind_tc_ok]
    split <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
  · simp only [IpNetwork.new, ipv6_new, Aeneas.Std.bind_tc_ok]
    split <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]

theorem ip_ip (net : IpNetwork) :
    IpNetwork.ip net = Result.ok (match net with | .V4 n => .V4 n.addr | .V6 n => .V6 n.addr) := by
  cases net <;> simp [IpNetwork.ip, ipv4_ip, ipv6_ip]

theorem ip_prefix (net : IpNetwork) :
    IpNetwork.prefix net = Result.ok (match net with | .V4 n => n.prefix | .V6 n => n.prefix) := by
  cases net <;> rfl

theorem is_ipv4 (net : IpNetwork) :
    IpNetwork.is_ipv4 net = Result.ok (match net with | .V4 _ => true | .V6 _ => false) := by
  cases net <;> rfl

theorem is_ipv6 (net : IpNetwork) :
    IpNetwork.is_ipv6 net = Result.ok (match net with | .V4 _ => false | .V6 _ => true) := by
  cases net <;> rfl

theorem ip_size (net : IpNetwork)
    (valid : match net with | .V4 n => n.prefix.val ≤ 32 | .V6 n => n.prefix.val ≤ 128) :
    IpNetwork.size net ⦃ out =>
      match net, out with
      | .V4 n, .V4 result => result.val = hostCount 32 n.prefix.val
      | .V6 n, .V6 result => result.val = hostCount 128 n.prefix.val
      | _, _ => False ⦄ := by
  cases net
  · unfold IpNetwork.size
    apply WP.spec_bind (ipv4_size _ valid)
    intro result h
    simpa using h
  · unfold IpNetwork.size
    apply WP.spec_bind (ipv6_size _ valid)
    intro result h
    simpa using h

end IpNetworkProofs
