import Proofs.Blocks

open Aeneas.Std Aeneas.Std.WP
open Adler32Spec

namespace adler32

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, (x + y) = Result.ok z ∧ z.val = x.val + y.val :=
  spec_result_ok (Usize.add_spec h)

theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, (x - y) = Result.ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := spec_result_ok (Usize.sub_spec h)
  exact ⟨z, hz, hv⟩

theorem slice_append (xs : List U8) (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) :
    xs.slice i k = xs.slice i j ++ xs.slice j k := by
  have htake := List.take_append_drop (j-i) ((xs.drop i).take (k-i))
  rw [List.take_take, List.drop_take, List.drop_drop] at htake
  have hmin : min (j-i) (k-i) = j-i := by omega
  simpa only [List.slice, hmin, show k-i-(j-i) = k-j by omega,
    show i+(j-i) = j by omega] using htake.symm

theorem slice_to_end (xs : List U8) (i : Nat) :
    xs.slice i xs.length = xs.drop i := by
  unfold List.slice
  exact (List.take_eq_self_iff _).mpr (by rw [List.length_drop])

private def groupContinue (input : Slice U8) (s : RollingAdler32) (pos : Usize) :
    Result (ControlFlow (RollingAdler32 × Usize) (RollingAdler32 × Usize)) := do
  let next ← pos + 16#usize
  let chunk ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    input {start := pos, «end» := next}
  let (a, b) ← do16 s.a s.b chunk
  Result.ok (.cont (⟨a, b⟩, next))

private theorem groupContinue_spec (input : Slice U8) (s : RollingAdler32) (pos : Usize) (stop : Nat)
    (hpos : pos.val + 16 ≤ stop) (hstop : stop ≤ input.val.length)
    (hs : rawSafe (observe s) (input.val.slice pos.val stop)) :
    ∃ out next, groupContinue input s pos = .ok (.cont (out, next)) ∧
      next.val = pos.val + 16 ∧ rawSafe (observe out) (input.val.slice next.val stop) ∧
      rawBuffer (observe out) (bytes (input.val.slice next.val stop)) =
        rawBuffer (observe s) (bytes (input.val.slice pos.val stop)) := by
  have hmax := input.length_ineq
  obtain ⟨next, hnext, hnextv⟩ := usize_add_ok pos 16#usize (by
    change pos.val + 16 ≤ Usize.max
    omega)
  change next.val = pos.val + 16 at hnextv
  obtain ⟨chunk, hchunk, hchunkv⟩ := slice_range_ok input pos next (by omega) (by omega)
  have hsplit : input.val.slice pos.val stop = chunk.val ++ input.val.slice next.val stop := by
    rw [hchunkv]
    exact slice_append input.val pos.val next.val stop (by omega) (by omega)
  rw [hsplit] at hs
  obtain ⟨hpre, hpost⟩ := rawSafe_split hs
  obtain ⟨a, b, hab, habv⟩ := do16_spec s chunk (by
    rw [hchunkv, List.slice_length, hnextv]; omega) hpre
  refine ⟨⟨a,b⟩, next, ?_, hnextv, ?_, ?_⟩
  · simp only [groupContinue, hnext, bind_ok, hchunk, hab]
    rfl
  · change rawSafe (a.val, b.val) _
    rwa [habv]
  · change rawBuffer (a.val, b.val) _ = _
    rw [habv, hsplit, rawBuffer_append]

private def groupInv (input : Slice U8) (stop residue : Nat) (target : State)
    (p : RollingAdler32 × Usize) : Prop :=
  p.2.val ≤ stop ∧
  (stop - p.2.val) % 16 = residue ∧
  rawSafe (observe p.1) (input.val.slice p.2.val stop) ∧
  rawBuffer (observe p.1) (bytes (input.val.slice p.2.val stop)) = target

private theorem group_loop_spec (input : Slice U8) (pos : Usize) (stop : Nat) (s : RollingAdler32)
    (hpos : pos.val ≤ stop) (hstop : stop ≤ input.val.length)
    (hs : rawSafe (observe s) (input.val.slice pos.val stop))
    (body : (RollingAdler32 × Usize) → Result (ControlFlow (RollingAdler32 × Usize) (RollingAdler32 × Usize)))
    (hbody : ∀ t cursor, cursor.val ≤ stop →
      (stop - cursor.val) % 16 = (stop - pos.val) % 16 →
      body (t,cursor) = if cursor.val + 16 ≤ stop then groupContinue input t cursor
        else .ok (.done (t,cursor))) :
    ∃ out cursor, loop body (s,pos) = .ok (out,cursor) ∧
      cursor.val ≤ stop ∧
      stop - cursor.val = (stop - pos.val) % 16 ∧
      rawSafe (observe out) (input.val.slice cursor.val stop) ∧
      rawBuffer (observe out) (bytes (input.val.slice cursor.val stop)) =
        rawBuffer (observe s) (bytes (input.val.slice pos.val stop)) := by
  let residue := (stop-pos.val) % 16
  let target := rawBuffer (observe s) (bytes (input.val.slice pos.val stop))
  have ht : WP.spec (loop body (s,pos)) (fun (out,cursor) =>
      cursor.val ≤ stop ∧ stop - cursor.val = residue ∧
      rawSafe (observe out) (input.val.slice cursor.val stop) ∧
      rawBuffer (observe out) (bytes (input.val.slice cursor.val stop)) = target) := by
    apply loop.spec_decr_nat (measure := fun p => stop - p.2.val)
      (inv := groupInv input stop residue target)
    · rintro ⟨t,cursor⟩ ⟨hcur,hres,hsafe,hrun⟩
      change cursor.val ≤ stop at hcur
      change (stop - cursor.val) % 16 = residue at hres
      rw [hbody t cursor hcur hres]
      split
      · rename_i hstep
        obtain ⟨out,next,hnext,hnv,hout,hraw⟩ :=
          groupContinue_spec input t cursor stop hstep hstop hsafe
        rw [hnext, WP.spec_ok]
        change groupInv input stop residue target (out,next) ∧ stop-next.val < stop-cursor.val
        refine ⟨⟨?_, ?_, hout, hraw.trans hrun⟩, by omega⟩
        · change next.val ≤ stop; omega
        · change (stop - next.val) % 16 = residue; omega
      · rename_i hdone
        rw [WP.spec_ok]
        change cursor.val ≤ stop ∧ stop-cursor.val = residue ∧ _
        exact ⟨hcur, by omega, hsafe, hrun⟩
    · exact ⟨hpos, rfl, hs, rfl⟩
  obtain ⟨⟨out,cursor⟩, hloop, hpost⟩ := spec_result_ok ht
  exact ⟨out,cursor,hloop,hpost⟩

theorem inner_loop_spec (s : RollingAdler32) (input : Slice U8) (pos stop : Usize)
    (hpos : pos.val ≤ stop.val) (hstop : stop.val ≤ input.val.length)
    (hmod : (stop.val - pos.val) % 16 = 0)
    (hs : rawSafe (observe s) (input.val.slice pos.val stop.val)) :
    ∃ out, RollingAdler32.update_buffer_loop1_loop0 s input pos stop = .ok (out,stop) ∧
      observe out = rawBuffer (observe s) (bytes (input.val.slice pos.val stop.val)) := by
  let body := fun (p : RollingAdler32 × Usize) =>
    RollingAdler32.update_buffer_loop1_loop0.body input stop p.1 p.2
  have hb : ∀ (t : RollingAdler32) (cursor : Usize), cursor.val ≤ stop.val →
      (stop.val - cursor.val) % 16 = (stop.val - pos.val) % 16 →
      body (t,cursor) = if cursor.val + 16 ≤ stop.val then groupContinue input t cursor
        else .ok (.done (t,cursor)) := by
    intro t cursor hcur hres
    rw [hmod] at hres
    unfold body RollingAdler32.update_buffer_loop1_loop0.body
    simp only [UScalar.lt_equiv]
    split <;> rename_i hlt
    · rw [ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right (by omega)]
  obtain ⟨out,cursor,hloop,hcur,hremain,_,hraw⟩ :=
    group_loop_spec input pos stop.val s hpos hstop hs body hb
  rw [hmod] at hremain
  have heq : cursor = stop := UScalar.eq_imp _ _ (by omega)
  subst cursor
  refine ⟨out, hloop, ?_⟩
  simpa [List.slice, rawBuffer] using hraw

theorem tail_groups_spec (s : RollingAdler32) (input : Slice U8) (pos : Usize)
    (hpos : pos.val ≤ input.val.length)
    (hs : rawSafe (observe s) (input.val.drop pos.val)) :
    ∃ out cursor,
      RollingAdler32.update_buffer_loop2 s input (Slice.len input) pos = .ok (out,cursor) ∧
      cursor.val ≤ input.val.length ∧ input.val.length - cursor.val < 16 ∧
      rawSafe (observe out) (input.val.drop cursor.val) ∧
      rawBuffer (observe out) (bytes (input.val.drop cursor.val)) =
        rawBuffer (observe s) (bytes (input.val.drop pos.val)) := by
  let body := fun (p : RollingAdler32 × Usize) =>
    RollingAdler32.update_buffer_loop2.body input (Slice.len input) p.1 p.2
  have hb : ∀ (t : RollingAdler32) (cursor : Usize), cursor.val ≤ input.val.length →
      (input.val.length - cursor.val) % 16 = (input.val.length - pos.val) % 16 →
      body (t,cursor) = if cursor.val + 16 ≤ input.val.length then groupContinue input t cursor
        else .ok (.done (t,cursor)) := by
    intro t cursor hcur _
    obtain ⟨delta,hdelta,hdeltaV⟩ := usize_sub_ok (Slice.len input) cursor (by simpa using hcur)
    simp only [body, RollingAdler32.update_buffer_loop2.body, hdelta, bind_ok, ge_iff_le,
      UScalar.le_equiv, Slice.len_val, Slice.length] at *
    change delta.val = input.val.length - cursor.val at hdeltaV
    have h16 : (16#usize).val = 16 := by decide
    rw [h16, hdeltaV]
    split <;> rename_i htest
    · rw [ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right (by omega)]
  obtain ⟨out,cursor,hloop,hcur,hremain,hpost,hraw⟩ :=
    group_loop_spec input pos input.val.length s hpos le_rfl
      (by rwa [slice_to_end]) body hb
  rw [slice_to_end, slice_to_end] at hraw
  rw [slice_to_end] at hpost
  exact ⟨out,cursor,hloop,hcur,by omega,hpost,hraw⟩

end adler32
