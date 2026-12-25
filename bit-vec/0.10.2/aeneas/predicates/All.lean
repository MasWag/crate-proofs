import Pred
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs
open bit_vec.Spec
variable {B : Type} {inst : BitBlock B} (L : LawfulBlock inst)

theorem delayed (m f : B) (xs : List B) :
    inspect (fun prev x => (decide (L.toNat prev = 2 ^ L.w - 1),x))
      (fun last => decide (L.toNat last = L.toNat m)) f xs = true ↔
    L.toNat f = (if xs.length = 0 then L.toNat m else 2 ^ L.w - 1) ∧
    ∀ j (hj : j < xs.length),
      L.toNat xs[j] = (if j+1 = xs.length then L.toNat m else 2 ^ L.w - 1) := by
  induction xs generalizing f with
  | nil => simp [inspect]
  | cons x xs ih =>
    simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons,
      Nat.succ_ne_zero, ite_false]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨hx,hxs⟩ (_|j) hj
      · simpa using hx
      · simpa using hxs j (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega),fun j hj => by simpa using! h (j+1) (by omega)⟩

theorem all_match (v : BitVec B) (hv : Valid L v) (m : B)
    (hm : L.toNat m = 2 ^ (L.w - (L.w - v.nbits.val % L.w) % L.w) - 1) :
    inspect (fun prev x => (decide (L.toNat prev = 2 ^ L.w - 1),x))
      (fun last => decide (L.toNat last = L.toNat m)) (notB L (zeroB L)) v.storage.val =
    (model L v).all id := by
  have hw := w_pos L
  have hlen := (valid_iff L v |>.mp hv).1
  have hstor := blocksFor_mul_eq L v.nbits.val
  rw [← hlen] at hstor
  have hs : (L.w - v.nbits.val % L.w) % L.w < L.w := Nat.mod_lt _ hw
  rw [Bool.eq_iff_iff,delayed,all_true_iff L v hv,and_iff_right]
  · apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [hm]
    split
    · rename_i hlast
      rw [← hlast,Nat.succ_mul] at hstor
      rw [show min L.w (v.nbits.val - j * L.w) = L.w - (L.w - v.nbits.val % L.w) % L.w by omega]
    · have hle : (j+1+1) * L.w ≤ v.storage.val.length * L.w := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul,Nat.succ_mul] at hle
      rw [show min L.w (v.nbits.val - j * L.w) = L.w by omega]
  · rw [toNat_notB,toNat_zeroB,Nat.sub_zero]
    split
    · rename_i h0
      rw [h0,Nat.zero_mul] at hstor
      rw [hm,show v.nbits.val = 0 by omega]
      simp
    · rfl

/-- The generated call returns the new capture and an identity writeback.
    The test concerns the old capture even when it returns false. -/
theorem captured_step (prev x : B) :
    (BitVec.all.closure.Insts.CoreOpsFunctionFnMutTupleBBool inst).call_mut prev x =
      ok (decide (L.toNat prev = 2 ^ L.w - 1), x, fun c => c) := by
  simp [BitVec.all.closure.Insts.CoreOpsFunctionFnMutTupleBBool.call_mut,
    zero_eq L, not_eq L, eq_eq L, toNat_zeroB, toNat_notB]

theorem all_release (v : BitVec B) (hv : Valid L v) :
    BitVec.all inst v = ok ((model L v).all id) := by
  obtain ⟨m,he,hm⟩ := spec_iff_exists.1 (mask_for_bits_spec L v.nbits)
  have hs := scan L (fun c x => do
    let (b,g,back) ← (BitVec.all.closure.Insts.CoreOpsFunctionFnMutTupleBBool inst).call_mut c x
    ok (b,back g))
    (fun prev x => (decide (L.toNat prev = 2 ^ L.w - 1),x)) (by
      intro f x
      rw [captured_step L]
      simp)
    (fun last => decide (L.toNat last = L.toNat m)) v.storage.val ⟨⟨alloc.vec.Vec.deref v.storage,0⟩⟩
    (by simp [remaining, alloc.vec.Vec.deref]) (notB L (zeroB L))
  obtain ⟨b,j,g,hs',hb⟩ := hs
  rw [all_match L v hv m hm] at hb
  simp only [BitVec.all, BitVec.ensure_invariant, BitVec.blocks, core.slice.Slice.iter,
    bind_ok, zero_eq L, not_eq L, allCaptured, hs', Aeneas.Std.uncurry, he, eq_eq L, ← hb]
  cases b <;> simp
end bit_vec.Proofs
