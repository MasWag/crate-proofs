import Logic
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs
open bit_vec.Spec
variable {B F : Type} {inst : BitBlock B} (L : LawfulBlock inst)

def inspect (p : F → B → Bool × F) (finish : F → Bool) (f : F) : List B → Bool
  | [] => finish f
  | x :: xs => (p f x).1 && inspect p finish (p f x).2 xs

include L in
theorem scan (call : F → B → Result (Bool × F)) (p : F → B → Bool × F)
    (hc : ∀ f x, call f x = ok (p f x)) (finish : F → Bool)
    (xs : List B) (i : Blocks B) (hi : remaining i = xs) (f : F) :
    ∃ b j g, runAll (Blocks.Insts.CoreIterTraitsIteratorIterator inst) call i f = ok (b,j,g) ∧
      (b && finish g) = inspect p finish f xs := by
  induction xs generalizing i f with
  | nil =>
    obtain ⟨r,k,he,hr,_⟩ := blocks_next_eq L i
    rw [hi] at hr
    subst r
    refine ⟨true,k,f,?_, by simp [inspect]⟩
    rw [runAll.eq_1]
    simp [Blocks.Insts.CoreIterTraitsIteratorIterator, he, Aeneas.Std.uncurry]
  | cons x xs ih =>
    obtain ⟨r,k,he,hr,hk⟩ := blocks_next_eq L i
    rw [hi] at hr hk
    subst r
    rw [runAll.eq_1]
    simp only [Blocks.Insts.CoreIterTraitsIteratorIterator, he, List.head?_cons,
      bind_ok, hc, inspect, Aeneas.Std.uncurry]
    cases hp : (p f x).1 with
    | false => exact ⟨false,k,(p f x).2,by simp,by simp⟩
    | true =>
      obtain ⟨b,j,g,h1,h2⟩ := ih k hk (p f x).2
      exact ⟨b,j,g,by simpa using h1,by simpa using h2⟩

theorem none_match (xs : List B) :
    inspect (fun (_ : Unit) x => (decide (L.toNat x = 0),())) (fun _ => true) () xs =
      xs.all (fun x => decide (L.toNat x = 0)) := by
  induction xs <;> simp_all [inspect]

theorem none_release (v : BitVec B) (hv : Valid L v) :
    BitVec.none inst v = ok (!(model L v).any id) := by
  have hs := scan L (BitVec.none.closure.Insts.CoreOpsFunctionFnMutTupleBBool.call_mut inst)
    (fun (_ : Unit) x => (decide (L.toNat x = 0),())) (by
      intro f x
      simp [BitVec.none.closure.Insts.CoreOpsFunctionFnMutTupleBBool.call_mut,
        zero_eq L, eq_eq L, toNat_zeroB])
    (fun _ => true) v.storage.val ⟨⟨alloc.vec.Vec.deref v.storage,0⟩⟩
    (by simp [remaining, alloc.vec.Vec.deref]) ()
  obtain ⟨b,j,g,he,hb⟩ := hs
  simp only [Bool.and_true,none_match] at hb
  simp only [BitVec.none,BitVec.blocks,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.all.default,bind_ok,he,Aeneas.Std.uncurry]
  rw [hb]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, Bool.not_eq_true', ← blocks_zero_iff_model L v hv]
  simp only [decide_eq_true_eq]
  exact ⟨fun h j _ => h _ (List.getElem_mem _), fun h x hx => by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    exact h _ hj⟩

theorem any_release (v : BitVec B) (hv : Valid L v) :
    BitVec.any inst v = ok ((model L v).any id) := by
  simp [BitVec.any, none_release L v hv]
end bit_vec.Proofs
