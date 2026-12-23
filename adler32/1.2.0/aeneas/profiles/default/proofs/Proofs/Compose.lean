import Proofs.Buffer
import Proofs.Remove

open Aeneas.Std
open Adler32Spec

namespace adler32

theorem observe_injective {s t : RollingAdler32} (h : observe s = observe t) : s = t := by
  cases s
  cases t
  have ⟨ha,hb⟩ := Prod.mk.inj h
  exact RollingAdler32.mk.injEq .. |>.mpr
    ⟨UScalar.eq_imp _ _ ha, UScalar.eq_imp _ _ hb⟩

private theorem buffer_valid {s : RollingAdler32} {seed : State} {xs : List Nat}
    (h : observe s = buffer seed xs) : valid s := by
  rw [← normalize_rawBuffer] at h
  have ⟨ha,hb⟩ := Prod.mk.inj h
  change s.a.val = (rawBuffer seed xs).1 % base at ha
  change s.b.val = (rawBuffer seed xs).2 % base at hb
  unfold valid
  constructor
  · rw [ha]; unfold base; omega
  · rw [hb]; unfold base; omega

theorem update_buffer_append_spec (s : RollingAdler32) (xs ys whole : Slice U8) (hs : valid s)
    (hx : sliceHeadroom xs) (hy : sliceHeadroom ys) (hw : sliceHeadroom whole)
    (hbytes : whole.val = xs.val ++ ys.val) :
    ∃ out, RollingAdler32.update_buffer s whole = .ok out ∧
      (do let mid ← RollingAdler32.update_buffer s xs
          RollingAdler32.update_buffer mid ys) = Result.ok out := by
  obtain ⟨mid,hm,hmv⟩ := update_buffer_spec s xs hs hx
  obtain ⟨out,ho,hov⟩ := update_buffer_spec mid ys (buffer_valid hmv) hy
  obtain ⟨one,hn,hnv⟩ := update_buffer_spec s whole hs hw
  have heq : out = one := by
    apply observe_injective
    rw [hov, hmv, hnv, hbytes]
    simp only [bytes, List.map_append, buffer_append]
  subst one
  exact ⟨out,hn,by simp only [hm, ho, bind_ok]⟩

theorem from_buffer_hash_spec (input : Slice U8) (hsize : sliceHeadroom input) :
    ∃ out, (do let s ← RollingAdler32.from_buffer input
               RollingAdler32.hash s) = Result.ok out ∧
      out.val = pack (buffer initial (bytes input.val)) := by
  obtain ⟨s,hs,hsv⟩ := from_buffer_spec input hsize
  obtain ⟨out,ho,hov⟩ := hash_spec s (buffer_valid hsv)
  exact ⟨out, by simp only [hs, ho, bind_ok], by rw [hov,hsv]⟩

theorem hash_remove_large_window (input : Slice U8)
    (hinput : input.val = 255#u8 :: List.replicate 66032 0#u8) :
    ∃ out, (do let s ← RollingAdler32.from_buffer input
               let rolled ← RollingAdler32.remove s 66033#usize 255#u8
               RollingAdler32.hash rolled) = Result.ok out ∧
      out.val = 0x02e00001 ∧
      out.val ≠ pack (buffer initial (List.replicate 66032 0)) := by
  have hlen : input.val.length = 66033 := by rw [hinput]; simp only [List.length_cons, List.length_replicate]
  have hsize : sliceHeadroom input := by
    unfold sliceHeadroom
    rw [hlen]
    rcases Usize.bounds_eq with h32 | h64
    · rw [h32, U32.max_eq]; decide
    · rw [h64, U64.max_eq]; decide
  obtain ⟨s,hs,hsv⟩ := from_buffer_spec input hsize
  have hbytes : bytes input.val = 255 :: List.replicate 66032 0 := by
    simp only [hinput, List.map_cons, List.map_replicate]
    rfl
  have hstart : observe s = (256,30) := by
    rw [hsv,hbytes]
    unfold buffer
    rw [List.foldl_cons]
    change (List.replicate 66032 0).foldl step (256,256) = _
    rw [fold_zeros _ _ _ (by decide) (by decide)]
    decide
  have heq : s = ⟨256#u32,30#u32⟩ := observe_injective hstart
  obtain ⟨rolled,hr,hrv,_⟩ := remove_large_window_counterexample
  have hrolled : valid rolled := by
    have ⟨ha,hb⟩ := Prod.mk.inj hrv
    unfold valid
    exact ⟨by rw [ha]; decide, by rw [hb]; decide⟩
  obtain ⟨out,ho,hov⟩ := hash_spec rolled hrolled
  refine ⟨out,?_,?_,?_⟩
  · simp only [hs, bind_ok, heq, hr, ho]
  · rw [hov,hrv]; decide
  · rw [hov,hrv]
    change pack (1,736) ≠ pack ((List.replicate 66032 0).foldl step (1,0))
    rw [fold_zeros _ _ _ (by decide) (by decide)]
    decide

end adler32
