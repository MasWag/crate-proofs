import Math

open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs
open bit_vec.Spec

variable {B F : Type} {inst : BitBlock B} (L : LawfulBlock inst)

def exactSum (r : Result U64) (n : Nat) : Prop :=
  if n ≤ U64.max then ∃ u, r = ok u ∧ u.val = n else r = fail .integerOverflow

theorem overflow (a b : U64) (h : ¬ a.val + b.val ≤ U64.max) :
    a + b = fail .integerOverflow := by
  change UScalar.tryMk .U64 _ = _
  have hh : ¬ UScalar.check_bounds .U64 (a.val + b.val) := by
    simp only [UScalar.check_bounds, decide_eq_true_eq]
    change ¬ a.val + b.val < 18446744073709551616
    scalar_tac
  simp only [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_right hh]
  rfl

include L in
theorem mapped (fn : core.ops.function.FnMut F B U64) (f : F) (g : B → Nat)
    (hf : ∀ b, ∃ u, fn.call_mut f b = ok (u,f) ∧ u.val = g b)
    (s : Slice B) (xs : List B) (i : Nat) (h : s.val.drop i = xs) (a : U64) :
    exactSum (fold64 (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (Blocks.Insts.CoreIterTraitsIteratorIterator inst) fn)
      ⟨⟨⟨s,i⟩⟩,f⟩ a) (a.val + (xs.map g).sum) := by
  induction xs generalizing i a with
  | nil =>
    have hi := Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)
    rw [fold64.eq_1]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      Blocks.Insts.CoreIterTraitsIteratorIterator,
      Blocks.Insts.CoreIterTraitsIteratorIterator.next, core.slice.iter.IteratorSliceIter.next,
      core.option.OptionShared0T.cloned, hi, Aeneas.Std.uncurry, exactSum]
    scalar_tac
  | cons x xs ih =>
    have hi : i < s.val.length := by
      have hh := congrArg List.length h
      simp at hh
      omega
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
    obtain ⟨u,hu,hv⟩ := hf x
    rw [fold64.eq_1]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
      Blocks.Insts.CoreIterTraitsIteratorIterator,
      Blocks.Insts.CoreIterTraitsIteratorIterator.next, core.slice.iter.IteratorSliceIter.next,
      core.option.OptionShared0T.cloned, hi, Aeneas.Std.uncurry, L.clone_ok]
    have hx : s[i] = x := h.1
    erw [hx, hu, bind_ok]
    by_cases hb : a.val + u.val ≤ U64.max
    · obtain ⟨v,he,he'⟩ := spec_iff_exists.1 (U64.add_spec hb)
      rw [he, bind_ok, ← Nat.add_assoc, ← hv, ← he']
      exact ih _ h.2 v
    · rw [overflow a u hb, exactSum, ite_eq_right (by omega)]
      simp
end bit_vec.Proofs
