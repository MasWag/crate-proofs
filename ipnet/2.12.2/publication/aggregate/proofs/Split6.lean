import Output6
open Aeneas Aeneas.Std Result CidrModel
noncomputable section
namespace Aggregate6

/-- A network crossing the gap would cover its first missing address. -/
theorem split_cover (p : Interval) (ps : List Interval)
    (hg : ∀ q ∈ ps, gap p q) (cs : List Aggregate6.Net)
    (hc : ∀ a, unionOf cs a ↔ covers (p::ps) a) :
    ∃ l r, l.length + r.length = cs.length ∧
      (∀ n ∈ l, n ∈ cs) ∧ (∀ n ∈ r, n ∈ cs) ∧
      (∀ a, unionOf l a ↔ p.1.val ≤ a ∧ a ≤ p.2.val) ∧
      (∀ a, unionOf r a ↔ covers ps a) := by
  let left := fun n : Aggregate6.Net => decide (lower 128 (ipv6Value n.addr) n.prefix_len.val ≤ p.2.val)
  have tailAbove : ∀ a, covers ps a → p.2.val + 1 < a := by
    rintro a ⟨q,hq,h,_⟩
    exact lt_of_lt_of_le (hg q hq) h
  have whole (a : Nat) : unionOf cs a ↔ (p.1.val ≤ a ∧ a ≤ p.2.val) ∨ covers ps a := by
    rw [hc]
    simp only [covers, List.mem_cons, or_and_right, exists_or, exists_eq_left]
  have missing : ¬ unionOf cs (p.2.val + 1) := by
    rw [whole]
    rintro (h|h)
    · omega
    · exact lt_irrefl _ (tailAbove _ h)
  refine ⟨cs.filter left,cs.filter (fun n => !left n),?_,?_,?_,?_,?_⟩
  · clear missing whole hc
    induction cs with
    | nil => rfl
    | cons x xs ih => cases hx : left x <;> simp [hx] <;> omega
  · exact fun n h => (List.mem_filter.mp h).1
  · exact fun n h => (List.mem_filter.mp h).1
  · intro a
    constructor
    · rintro ⟨n,hn,hl,hu⟩
      obtain ⟨hm,he⟩ := List.mem_filter.mp hn
      simp only [left,decide_eq_true_eq] at he
      rcases (whole a).mp ⟨n,hm,hl,hu⟩ with h|h
      · exact h
      · have := tailAbove a h
        exact (missing ⟨n,hm,by omega,by omega⟩).elim
    · intro h
      obtain ⟨n,hn,hl,hu⟩ := (whole a).mpr (.inl h)
      exact ⟨n,List.mem_filter.mpr ⟨hn,decide_eq_true (hl.trans h.2)⟩,hl,hu⟩
  · intro a
    constructor
    · rintro ⟨n,hn,hl,hu⟩
      obtain ⟨hm,he⟩ := List.mem_filter.mp hn
      simp [left] at he
      exact ((whole a).mp ⟨n,hm,hl,hu⟩).resolve_left (by omega)
    · intro h
      obtain ⟨n,hn,hl,hu⟩ := (whole a).mpr (.inr h)
      refine ⟨n,List.mem_filter.mpr ⟨hn,?_⟩,hl,hu⟩
      simp [left]
      have := tailAbove a h
      by_contra hx
      exact missing ⟨n,hn,by omega,by omega⟩

end Aggregate6
