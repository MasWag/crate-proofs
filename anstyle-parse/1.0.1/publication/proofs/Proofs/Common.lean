import Specs

/-!
# Shared helpers: extracting `ok` results from Aeneas WP triples, clone of arrays/slices.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse AnstyleParseSpec

namespace AnstyleParseProofs

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

theorem cloneArray_eq {T : Type} {N : Usize} (inst : core.clone.Clone T) (a : Array T N)
    (h : ∀ x ∈ a.val, inst.clone x = ok x) : core.array.CloneArray.clone inst a = ok a := by
  obtain ⟨x, hx, hp⟩ := ok_of_spec (core.array.CloneArray.clone_spec inst a h)
  rw [hx, hp]

theorem sliceClone_eq {T : Type} (cl : T → Result T) (s : Slice T)
    (h : ∀ x ∈ s.val, cl x = ok x) : Slice.clone cl s = ok s := by
  obtain ⟨x, hx, hp⟩ := ok_of_spec (Slice.clone_spec (clone := cl) h)
  rw [hx, hp]

end AnstyleParseProofs
