import Proofs.State
import Proofs.Grammar

open Aeneas Aeneas.Std utf8_iter
namespace Utf8Iter

private theorem chars_size_hint_values {H O : Type} (h : handler.Utf8Handler H O)
    (self : handler.Utf8CharsWithHandler H O) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.size_hint h self
      ⦃ low high =>
        low.val = (self.remaining.val.length + 3) / 4 ∧
        high = some (Slice.len self.remaining) ⦄ := by
  dsimp only [handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.size_hint]
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  split
  · rename_i zero
    have hr0 : r.val = 0 := by rw [zero]; rfl
    simp only [WP.spec_ok, WP.uncurry'_pair, and_true]
    scalar_tac
  · rename_i nonzero
    have hr0 : 0 < r.val := by scalar_tac
    step as ⟨q', hq'⟩
    scalar_tac

theorem chars_size_hint_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : handler.Utf8CharsWithHandler H O) (pos : Nat) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.size_hint h self
      ⦃ low high =>
        let n := (Spec.partitionFrom pos (self.remaining.val.map asByte)).length
        low.val = (self.remaining.val.length + 3) / 4 ∧
        high = some (Slice.len self.remaining) ∧
        low.val ≤ n ∧ n ≤ (high.map (fun x => x.val)).getD 0 ⦄ := by
  apply WP.spec_mono (chars_size_hint_values h self)
  rintro ⟨lo, hi⟩ ⟨hlo, hhi⟩
  have hb := Spec.partitionFrom_size_hint pos (self.remaining.val.map asByte)
  simpa [hlo, hhi] using hb

theorem indices_size_hint_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : indices.Utf8CharIndicesWithHandler H O) :
    indices.Utf8CharIndicesWithHandler.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Output.size_hint
      h self ⦃ low high =>
        let n := (Spec.partitionFrom self.front_offset.val (self.iter.remaining.val.map asByte)).length
        low.val = (self.iter.remaining.val.length + 3) / 4 ∧
        high = some (Slice.len self.iter.remaining) ∧
        low.val ≤ n ∧ n ≤ (high.map (fun x => x.val)).getD 0 ⦄ :=
  chars_size_hint_spec h self.iter self.front_offset.val

end Utf8Iter
