import Proofs.Basic

open Aeneas.Std Adler32Spec

namespace adler32

private theorem loop0_suffix
    (buffer : Slice U8) (xs : List U8) (i : Nat) (n : Usize)
    (s : RollingAdler32) (hxs : buffer.val.drop i = xs) (hn : n.val = xs.length)
    (ha : s.a.val + 255 * xs.length ≤ 70000)
    (hb : s.b.val + 70000 * xs.length ≤ 1200000) :
    ∃ out, RollingAdler32.update_buffer_loop0 ⟨⟨buffer, i⟩, n⟩ s = .ok out ∧
      observe out = rawBuffer (observe s) (xs.map (fun (x : U8) => x.val)) := by
  induction xs generalizing i n s with
  | nil =>
    have hz : n.val = 0 := hn
    refine ⟨s, ?_, rfl⟩
    unfold RollingAdler32.update_buffer_loop0 loop
    simp [RollingAdler32.update_buffer_loop0.body,
      core.iter.adapters.take.IteratorTake.next, hz, bind_ok]
  | cons x xs ih =>
    have hlt : i < buffer.val.length := by
      have hlen := congrArg List.length hxs
      simp only [List.length_drop, List.length_cons] at hlen
      omega
    have hd := List.drop_eq_getElem_cons hlt
    rw [hxs] at hd
    obtain ⟨hx, ht⟩ := List.cons.inj hd
    have hnz : n.val ≠ 0 := by simp at hn; omega
    obtain ⟨n', hsub, hn', _⟩ := spec_result_ok
      (Usize.sub_spec (x := n) (y := 1#usize) (by
        change 1 ≤ n.val
        omega))
    let byte := core.convert.num.FromU32U8.from x
    have hbyte : byte.val ≤ 255 := by
      dsimp [byte]
      rw [core.convert.num.FromU32U8.from_val_eq]
      have := U8.lt_succ_max x
      omega
    simp only [List.length_cons] at ha hb hn
    obtain ⟨a', haddA, hva⟩ := u32_add_ok s.a byte (by omega)
    obtain ⟨b', haddB, hvb⟩ := u32_add_ok s.b a' (by omega)
    have hnext :
        core.iter.adapters.take.IteratorTake.next
          (core.iter.traits.iterator.IteratorSliceIter U8) ⟨⟨buffer, i⟩, n⟩ =
            .ok (some x, ⟨⟨buffer, i+1⟩, n'⟩) := by
      simp [core.iter.adapters.take.IteratorTake.next, hnz, hsub, bind_ok,
        core.slice.iter.IteratorSliceIter.next, hlt]
      exact hx.symm
    obtain ⟨out, hout, hobs⟩ := ih (i+1) n' ⟨a', b'⟩ ht.symm
      (by
        have hone : (1#usize : Usize).val = 1 := by scalar_tac
        omega)
      (by dsimp; omega) (by dsimp; omega)
    have hbody : RollingAdler32.update_buffer_loop0.body ⟨⟨buffer, i⟩, n⟩ s =
        .ok (.cont (⟨⟨buffer, i+1⟩, n'⟩, ⟨a', b'⟩)) := by
      have haddA' : s.a + core.convert.num.FromU32U8.from x = Result.ok a' := haddA
      simp [RollingAdler32.update_buffer_loop0.body, hnext, bind_ok, lift, haddA', haddB]
    refine ⟨out, ?_, ?_⟩
    · unfold RollingAdler32.update_buffer_loop0 loop
      simp only [hbody, bind_ok]
      exact hout
    · rw [hobs]
      change rawBuffer (observe ⟨a', b'⟩) (xs.map (fun (x : U8) => x.val)) =
        rawBuffer (rawStep (observe s) x.val) (xs.map (fun (x : U8) => x.val))
      congr 1
      simp [observe, rawStep, hva, hvb, byte, core.convert.num.FromU32U8.from_val_eq]

theorem update_buffer_short_spec (s : RollingAdler32) (buffer : Slice U8) (hs : valid s)
    (hlen : buffer.val.length < 16) :
    ∃ out, RollingAdler32.update_buffer s buffer = .ok out ∧
      observe out = Adler32Spec.buffer (observe s) (buffer.val.map (fun (x : U8) => x.val)) := by
  obtain ⟨ha, hb⟩ := hs
  by_cases hsingle : buffer.len = 1#usize
  · have hsize : buffer.val.length = 1 := by
      have hh := congrArg (fun (n : Usize) => n.val) hsingle
      change buffer.val.length = 1 at hh
      exact hh
    have hi : 0 < buffer.val.length := by omega
    let x : U8 := buffer.val[0]
    have hindex : Slice.index_usize buffer 0#usize = .ok x := by
      simp [Slice.index_usize, hi, x]
    obtain ⟨out, hout, hobs⟩ := update_spec s x ⟨ha, hb⟩
    refine ⟨out, by simp [RollingAdler32.update_buffer, hsingle, hindex, bind_ok, hout], ?_⟩
    have hl : buffer.val = [x] := by
      have hdrop : buffer.val.drop 1 = [] := List.drop_eq_nil_of_le (by omega)
      have hh := List.drop_eq_getElem_cons hi
      simpa [x, hdrop] using hh
    rw [hobs, hl]
    simp [Adler32Spec.buffer, Adler32Spec.step, Adler32Spec.normalize, Nat.mod_add_mod]
  · have hlt : buffer.len < 16#usize := by scalar_tac
    obtain ⟨t, ht, hobs⟩ := loop0_suffix buffer buffer.val 0 buffer.len s
      (by simp) (Slice.len_val buffer) (by omega) (by omega)
    have hbytes : ∀ x ∈ buffer.val.map (fun (x : U8) => x.val), x ≤ 255 := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      have := U8.lt_succ_max b
      omega
    obtain ⟨hraw, _⟩ := rawBuffer_bounds (observe s) (buffer.val.map (fun (x : U8) => x.val)) hbytes
    rw [← hobs] at hraw
    simp only [observe, List.length_map] at hraw
    have hsmall : t.a.val < 2 * Adler32Spec.base := by
      unfold Adler32Spec.base
      omega
    have hmodA : ∃ a, (if t.a ≥ BASE then t.a - BASE else .ok t.a) = Result.ok a ∧
        a.val = t.a.val % Adler32Spec.base := by
      by_cases hge : t.a ≥ BASE
      · have hle : BASE.val ≤ t.a.val := hge
        obtain ⟨a, hsub, hva⟩ := u32_sub_ok t.a BASE hle
        refine ⟨a, by simpa only [ite_eq_left hge], ?_⟩
        rw [hva, base_val]
        change t.a.val - 65521 = t.a.val % 65521
        rw [Nat.mod_eq_sub_mod (by rwa [base_val] at hle), Nat.mod_eq_of_lt]
        unfold Adler32Spec.base at hsmall
        omega
      · refine ⟨t.a, by simp [hge], ?_⟩
        apply (Nat.mod_eq_of_lt _).symm
        change ¬ BASE.val ≤ t.a.val at hge
        rw [base_val] at hge
        exact Nat.lt_of_not_ge hge
    obtain ⟨a, ha', hva⟩ := hmodA
    obtain ⟨b, hb', hvb⟩ := u32_mod_base_ok t.b
    refine ⟨⟨a,b⟩, ?_, ?_⟩
    · simp only [RollingAdler32.update_buffer, ite_eq_right hsingle, ite_eq_left hlt,
        core.slice.Slice.iter, core.iter.traits.iterator.Iterator.take.trait_default,
        core.iter.traits.iterator.Iterator.take.default, bind_ok, ht, ha', hb']
    · rw [← normalize_rawBuffer, ← hobs]
      simp [observe, Adler32Spec.normalize, hva, hvb]

end adler32
