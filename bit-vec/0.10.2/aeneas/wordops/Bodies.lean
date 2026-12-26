import Logic
import Loops
open Aeneas Aeneas.Std Result WP ControlFlow
namespace bit_vec.Proofs
open bit_vec.Spec
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem clear_words (s : Slice B) :
    BitVec.clear_loop inst ⟨s,0⟩ (fun x => x) ⦃ r =>
      r.slice.val = s.val.map (fun _ => zeroB L) ⦄ := by
  unfold BitVec.clear_loop
  apply writeback (fun _ => zeroB L) finish id (fun _ => rfl)
  intro t i back
  by_cases h : i < t.val.length
  · simp [BitVec.clear_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h, zero_eq L]
  · simp [BitVec.clear_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h, finish]

theorem set_all_words (s : Slice B) :
    BitVec.set_all_loop inst ⟨s,0⟩ (fun x => x) ⦃ r =>
      r.slice.val = s.val.map (fun _ => notB L (zeroB L)) ⦄ := by
  unfold BitVec.set_all_loop
  apply writeback (fun _ => notB L (zeroB L)) finish id (fun _ => rfl)
  intro t i back
  by_cases h : i < t.val.length
  · simp [BitVec.set_all_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h, zero_eq L, not_eq L]
  · simp [BitVec.set_all_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h, finish]

theorem negate_words (s : Slice B) :
    BitVec.negate_loop inst ⟨s,0⟩ (fun x => x) ⦃ r =>
      r.slice.val = s.val.map (notB L) ⦄ := by
  unfold BitVec.negate_loop
  apply writeback (notB L) finish id (fun _ => rfl)
  intro t i back
  by_cases h : i < t.val.length
  · simp [BitVec.negate_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h, not_eq L]
    rfl
  · simp [BitVec.negate_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h, finish]

theorem fill_words (block : B) (s : Slice B) :
    BitVec.fill_loop ⟨s,0⟩ (fun x => x) block ⦃ r =>
      (finish r).slice.val = s.val.map (fun _ => block) ⦄ := by
  unfold BitVec.fill_loop
  apply writeback (fun _ => block) id finish (fun _ => rfl)
  intro t i back
  by_cases h : i < t.val.length
  · simp [BitVec.fill_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h]
  · simp [BitVec.fill_loop.body, core.slice.iter.IteratorIterMut.next,
      stepWords, Aeneas.Std.uncurry, h]
end bit_vec.Proofs
