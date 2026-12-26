import BitVecRs
open Aeneas Aeneas.Std Result WP ControlFlow
namespace bit_vec.Proofs
universe u
variable {B : Type u}
abbrev Cursor (B : Type u) := core.slice.iter.IterMut B
abbrev Frame (B : Type u) := Cursor B × (Cursor B → Cursor B)

theorem patch_cons (l : List B) (x y : B) (r : List B) :
    (l ++ x :: r).set l.length y = l ++ y :: r := by
  induction l <;> simp [*]

def suffixMap (s : List B) (g : B → B) (i : Nat) :=
  s.take i ++ (s.drop i).map g

theorem patch_suffix (s : List B) (g : B → B) (i : Nat) (hi : i < s.length) :
    (suffixMap s g (i+1)).set i (g s[i]) = suffixMap s g i := by
  unfold suffixMap
  rw [List.take_succ_eq_append_getElem hi, List.append_assoc, List.singleton_append,
      List.drop_eq_getElem_cons hi, List.map_cons]
  have hs := patch_cons (s.take i) s[i] (g s[i]) ((s.drop (i+1)).map g)
  simpa only [List.length_take, Nat.min_eq_left hi.le] using hs

def stepWords {Out : Type u} (g : B → B) (stop : Frame B → Out)
    (s : Slice B) (i : Nat) (back : Cursor B → Cursor B) :
    Result (ControlFlow (Frame B) Out) :=
  if hi : i < s.val.length then
    ok (cont (⟨s,i+1⟩, fun im => back {im with slice := im.slice.setAtNat i (g s.val[i])}))
  else ok (done (stop (⟨s,i⟩,back)))

def finish (x : Frame B) : Cursor B := x.2 x.1

theorem writeback {Out : Type u} (g : B → B) (stop : Frame B → Out)
    (view : Out → Cursor B) (hv : ∀ x, view (stop x) = finish x)
    (body : Frame B → Result (ControlFlow (Frame B) Out))
    (hb : ∀ s i back, body (⟨s,i⟩,back) = stepWords g stop s i back) (s : Slice B) :
    loop body (⟨s,0⟩,fun x => x) ⦃ r => (view r).slice.val = s.val.map g ⦄ := by
  apply loop.spec_decr_nat (fun x : Frame B => s.val.length - x.1.i)
    (fun x => x.1.slice = s ∧ ∀ z : Cursor B,
      z.slice.val = suffixMap s.val g x.1.i → (x.2 z).slice.val = s.val.map g)
  · rintro ⟨⟨s',i⟩,back⟩ ⟨hs,hw⟩
    change s' = s at hs
    subst s'
    rw [hb, stepWords]
    split
    · rename_i hi
      apply (spec_ok _).mpr
      refine ⟨⟨rfl, ?_⟩, by dsimp; omega⟩
      intro z hz
      apply hw
      simp only [Slice.setAtNat, Slice.from_val]
      rw [hz]
      exact patch_suffix _ _ _ hi
    · rename_i hi
      apply (spec_ok _).mpr
      dsimp only
      rw [hv]
      apply hw
      simp [suffixMap, List.take_of_length_le (Nat.le_of_not_gt hi),
        List.drop_eq_nil_of_le (Nat.le_of_not_gt hi)]
  · exact ⟨rfl,fun z hz => by simpa [suffixMap] using hz⟩
end bit_vec.Proofs
