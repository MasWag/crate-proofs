import Proofs.Groups
import Proofs.Short
import Proofs.Codec

open Aeneas.Std Aeneas.Std.WP
open Adler32Spec

namespace adler32

def canonical (s : RollingAdler32) : Prop := s.a.val < base ∧ s.b.val < base

private theorem canonical_valid {s : RollingAdler32} (h : canonical s) : valid s := by
  unfold canonical base at h
  exact ⟨by omega, by omega⟩

private theorem canonical_normalize {s : RollingAdler32} (h : canonical s) :
    Adler32Spec.normalize (observe s) = observe s := by
  obtain ⟨ha, hb⟩ := h
  simp [Adler32Spec.normalize, observe, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem mod_state (s : RollingAdler32) :
    ∃ a b : U32, (s.a % BASE) = Result.ok a ∧ (s.b % BASE) = Result.ok b ∧
      (a.val,b.val) = Adler32Spec.normalize (observe s) ∧ canonical ⟨a,b⟩ := by
  obtain ⟨a,ha,haV⟩ := u32_mod_base_ok s.a
  obtain ⟨b,hb,hbV⟩ := u32_mod_base_ok s.b
  refine ⟨a,b,ha,hb,?_,?_⟩
  · simp [Adler32Spec.normalize, observe, haV, hbV]
  · exact ⟨haV ▸ Nat.mod_lt _ (by decide), hbV ▸ Nat.mod_lt _ (by decide)⟩

private def tailInv (input : Slice U8) (target : State) (p : RollingAdler32 × Usize) : Prop :=
  p.2.val ≤ input.val.length ∧ rawSafe (observe p.1) (input.val.drop p.2.val) ∧
    rawBuffer (observe p.1) (bytes (input.val.drop p.2.val)) = target

theorem tail_bytes_spec (s : RollingAdler32) (input : Slice U8) (pos : Usize)
    (hpos : pos.val ≤ input.val.length)
    (hs : rawSafe (observe s) (input.val.drop pos.val)) :
    ∃ out, RollingAdler32.update_buffer_loop3 s input (Slice.len input) pos = .ok out ∧
      observe out = rawBuffer (observe s) (bytes (input.val.drop pos.val)) := by
  let target := rawBuffer (observe s) (bytes (input.val.drop pos.val))
  have ht : WP.spec (RollingAdler32.update_buffer_loop3 s input (Slice.len input) pos)
      (fun out => observe out = target) := by
    unfold RollingAdler32.update_buffer_loop3
    apply loop.spec_decr_nat (measure := fun p => input.val.length - p.2.val)
      (inv := tailInv input target)
    · rintro ⟨t,cursor⟩ ⟨hcur,hrawSafe,hraw⟩
      change cursor.val ≤ input.val.length at hcur
      change rawSafe (observe t) (input.val.drop cursor.val) at hrawSafe
      change rawBuffer (observe t) (bytes (input.val.drop cursor.val)) = target at hraw
      obtain ⟨delta,hdelta,hdeltaV⟩ :=
        usize_sub_ok (Slice.len input) cursor (by simpa using hcur)
      simp only [Slice.len_val, Slice.length] at hdeltaV
      have hzero : (0#usize).val = 0 := by decide
      have htest : (0#usize < delta) ↔ cursor.val < input.val.length := by
        rw [UScalar.lt_equiv, hzero, hdeltaV]
        omega
      simp only [RollingAdler32.update_buffer_loop3.body, hdelta, bind_ok, gt_iff_lt, htest]
      split
      · rename_i hstep
        obtain ⟨x,hx,hxV⟩ := spec_result_ok (Slice.index_usize_spec input cursor hstep)
        have hdrop : input.val.drop cursor.val = [x] ++ input.val.drop (cursor.val + 1) := by
          rw [hxV, List.drop_eq_getElem_cons hstep]
          rfl
        rw [hdrop] at hrawSafe hraw
        obtain ⟨hfirst, hrest⟩ := rawSafe_split hrawSafe
        have hfit := hfirst [x] [] (by simp)
        obtain ⟨a,b,ha,hb,hab⟩ := raw_step_ok t x (by
          simpa only [List.map_cons, List.map_nil, rawBuffer, List.foldl_cons, List.foldl_nil] using hfit)
        have hab' : (a.val,b.val) = rawBuffer (observe t) (bytes [x]) := hab
        have hmax := input.length_ineq
        obtain ⟨next,hnext,hnextV⟩ := usize_add_ok cursor 1#usize (by
          change cursor.val + 1 ≤ Usize.max; omega)
        change next.val = cursor.val + 1 at hnextV
        simp only [hx, bind_ok, lift, ha, hb, hnext, WP.spec_ok]
        change tailInv input target (⟨a,b⟩,next) ∧
          input.val.length - next.val < input.val.length - cursor.val
        refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
        · change next.val ≤ input.val.length; omega
        · change rawSafe (a.val,b.val) (input.val.drop next.val)
          rw [hnextV, hab']
          exact hrest
        · change rawBuffer (a.val,b.val) (bytes (input.val.drop next.val)) = target
          rw [hnextV, hab', ← rawBuffer_append]
          exact hraw
      · rename_i hdone
        simp only [WP.spec_ok]
        change observe t = target
        have hend : cursor.val = input.val.length := by omega
        simpa [hend, rawBuffer] using hraw
    · exact ⟨hpos,hs,rfl⟩
  exact spec_result_ok ht

private theorem nmax_val : NMAX.val = 5552 := by
  unfold NMAX
  decide

private def outerInv (input : Slice U8) (target : State) (p : RollingAdler32 × Usize) : Prop :=
  p.2.val ≤ input.val.length ∧ valid p.1 ∧ (p.2.val = 0 ∨ canonical p.1) ∧
    buffer (observe p.1) (bytes (input.val.drop p.2.val)) = target

/-- The byte-slice model admits lengths up to usize::MAX. Rust allocatable byte
slices are bounded by isize::MAX, which implies the headroom needed here. -/
def sliceHeadroom (input : Slice U8) : Prop := input.val.length + 5552 ≤ Usize.max

theorem sliceHeadroom_of_rust_length (input : Slice U8)
    (h : input.val.length ≤ Usize.max / 2) : sliceHeadroom input := by
  unfold sliceHeadroom
  rcases Usize.bounds_eq with h32 | h64
  · rw [h32, U32.max_eq] at h ⊢
    omega
  · rw [h64, U64.max_eq] at h ⊢
    omega

theorem outer_loop_spec (s : RollingAdler32) (input : Slice U8)
    (hs : valid s) (hsize : sliceHeadroom input) :
    ∃ out pos,
      RollingAdler32.update_buffer_loop1 s input (Slice.len input) 0#usize = .ok (out,pos) ∧
      pos.val ≤ input.val.length ∧ input.val.length - pos.val < 5552 ∧
      valid out ∧ (pos.val = 0 ∨ canonical out) ∧
      buffer (observe out) (bytes (input.val.drop pos.val)) = buffer (observe s) (bytes input.val) := by
  let target := buffer (observe s) (bytes input.val)
  have ht : WP.spec (RollingAdler32.update_buffer_loop1 s input (Slice.len input) 0#usize)
      (fun (out,pos) => pos.val ≤ input.val.length ∧ input.val.length - pos.val < 5552 ∧
        valid out ∧ (pos.val = 0 ∨ canonical out) ∧
        buffer (observe out) (bytes (input.val.drop pos.val)) = target) := by
    unfold RollingAdler32.update_buffer_loop1
    apply loop.spec_decr_nat (measure := fun p => input.val.length - p.2.val)
      (inv := outerInv input target)
    · rintro ⟨t,pos⟩ ⟨hpos,htValid,hbase,hfold⟩
      unfold sliceHeadroom at hsize
      change pos.val ≤ input.val.length at hpos
      change pos.val = 0 ∨ canonical t at hbase
      change buffer (observe t) (bytes (input.val.drop pos.val)) = target at hfold
      obtain ⟨stop,hstop,hstopV⟩ := usize_add_ok pos NMAX (by rw [nmax_val]; omega)
      rw [nmax_val] at hstopV
      simp only [RollingAdler32.update_buffer_loop1.body, hstop, bind_ok, UScalar.le_equiv,
        Slice.len_val, Slice.length]
      split
      · rename_i hcontinue
        have hlen : (input.val.slice pos.val stop.val).length = 5552 := by
          rw [List.slice_length]; omega
        have hraw := rawSafe_of_valid htValid hlen.le
        obtain ⟨raw,hinner,hinnerV⟩ :=
          inner_loop_spec t input pos stop (by omega) hcontinue (by omega) hraw
        obtain ⟨a,b,ha,hb,hab,hout⟩ := mod_state raw
        simp only [hinner, bind_ok]
        change WP.spec (do
          let a' ← raw.a % BASE
          let b' ← raw.b % BASE
          Result.ok (ControlFlow.cont (RollingAdler32.mk a' b',stop))) _
        simp only [ha, hb, bind_ok, WP.spec_ok]
        refine ⟨⟨hcontinue, canonical_valid hout, Or.inr hout, ?_⟩, by omega⟩
        change buffer (a.val,b.val) (bytes (input.val.drop stop.val)) = target
        rw [hab, hinnerV, normalize_rawBuffer, ← buffer_append, ← List.map_append]
        rw [← slice_to_end input.val stop.val,
          ← slice_append input.val pos.val stop.val input.val.length (by omega) hcontinue,
          slice_to_end]
        exact hfold
      · rename_i hdone
        rw [WP.spec_ok]
        change pos.val ≤ input.val.length ∧ input.val.length - pos.val < 5552 ∧ _
        exact ⟨hpos, by omega, htValid, hbase, hfold⟩
    · exact ⟨by simp,hs,Or.inl rfl,by simp [target]⟩
  obtain ⟨⟨out,pos⟩,h,hprops⟩ := spec_result_ok ht
  exact ⟨out,pos,h,hprops⟩

theorem update_buffer_spec (s : RollingAdler32) (input : Slice U8)
    (hs : valid s) (hsize : sliceHeadroom input) :
    ∃ out, RollingAdler32.update_buffer s input = .ok out ∧
      observe out = buffer (observe s) (bytes input.val) := by
  by_cases hshort : input.val.length < 16
  · exact update_buffer_short_spec s input hs hshort
  · have hlenOne : Slice.len input ≠ 1#usize := by
      intro heq
      have hv := congrArg (fun x : Usize => x.val) heq
      rw [Slice.len_val] at hv
      change input.val.length = 1 at hv
      omega
    have hlenShort : ¬ Slice.len input < 16#usize := by
      rw [UScalar.lt_equiv, Slice.len_val]
      exact hshort
    obtain ⟨t,pos,houter,hpos,hremain,hvalid,hcan,hfold⟩ :=
      outer_loop_spec s input hs hsize
    unfold RollingAdler32.update_buffer
    simp only [hlenOne, hlenShort, ite_false, houter, bind_ok]
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
    change ∃ out, (if pos.val < input.val.length then (do
      let (mid,cursor) ← RollingAdler32.update_buffer_loop2 t input (Slice.len input) pos
      let last ← RollingAdler32.update_buffer_loop3 mid input (Slice.len input) cursor
      let a ← last.a % BASE
      let b ← last.b % BASE
      Result.ok ⟨a,b⟩) else Result.ok t) = Result.ok out ∧
        observe out = buffer (observe s) (bytes input.val)
    split
    · rename_i hmore
      have hsafe : rawSafe (observe t) (input.val.drop pos.val) :=
        rawSafe_of_valid hvalid (by rw [List.length_drop]; omega)
      obtain ⟨mid,cursor,hgroups,hcursor,_,hmid,hraw⟩ :=
        tail_groups_spec t input pos hpos hsafe
      obtain ⟨last,hlast,hlastV⟩ := tail_bytes_spec mid input cursor hcursor hmid
      obtain ⟨a,b,ha,hb,hab,_⟩ := mod_state last
      refine ⟨⟨a,b⟩, ?_, ?_⟩
      · simp only [hgroups, bind_ok]
        change (do
          let last' ← RollingAdler32.update_buffer_loop3 mid input (Slice.len input) cursor
          let a' ← last'.a % BASE
          let b' ← last'.b % BASE
          Result.ok (⟨a',b'⟩ : RollingAdler32)) = Result.ok ⟨a,b⟩
        simp only [hlast, ha, hb, bind_ok]
      · change (a.val,b.val) = _
        rw [hab, hlastV, hraw, normalize_rawBuffer]
        exact hfold
    · rename_i hdone
      have hend : pos.val = input.val.length := by omega
      have hnormalized : canonical t := hcan.resolve_left (by omega)
      have hfold' : Adler32Spec.normalize (observe t) = buffer (observe s) (bytes input.val) := by
        simpa [hend, buffer] using hfold
      rw [canonical_normalize hnormalized] at hfold'
      exact ⟨t, rfl, hfold'⟩

theorem from_buffer_spec (input : Slice U8) (hsize : sliceHeadroom input) :
    ∃ out, RollingAdler32.from_buffer input = .ok out ∧
      observe out = buffer initial (bytes input.val) := by
  let s : RollingAdler32 := ⟨1#u32,0#u32⟩
  have hs : valid s := by unfold valid; decide
  obtain ⟨out,hout,hv⟩ := update_buffer_spec s input hs hsize
  exact ⟨out, by simpa only [RollingAdler32.from_buffer, new_spec, bind_ok] using hout, hv⟩

end adler32
