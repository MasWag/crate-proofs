import Output
open Aeneas Aeneas.Std Result CidrModel
namespace Aggregate

/-- A 64-bit usize can hold the entire IPv4 address count. -/
theorem aggregate_ipv4 (v : Nets) (hp : ∀ n ∈ v.val, n.prefix_len.val ≤ 32)
    (hw : 2 ^ 32 ≤ Usize.max) :
    ∃ out, aggregate v = ok out ∧ canonical out.val ∧ out.val.Pairwise ordered ∧
      ∀ a, unionOf out.val a ↔ unionOf v.val a := by
  obtain ⟨xs,hc,ho,hu,hs⟩ := aggregate_output v hp
  have h := span_bound xs 0 (2^32) (Nat.zero_le _) ho
    (fun n _ => ⟨Nat.zero_le _,ipv4Value_bound n.addr⟩)
  obtain ⟨out,he,hv⟩ := hs (by omega)
  exact ⟨out,he,by rw [hv]; exact ⟨hc,ho,hu⟩⟩

end Aggregate
