import Proofs.Basic

open Aeneas.Std Aeneas.Std.WP
open Adler32Spec

namespace adler32

abbrev bytes (xs : List U8) := xs.map (fun x => x.val)

def rawSafe (s : State) (xs : List U8) : Prop :=
  ∀ pre post, xs = pre ++ post →
    (rawBuffer s (bytes pre)).1 < word ∧ (rawBuffer s (bytes pre)).2 < word

theorem rawBuffer_append (s : State) (xs ys : List U8) :
    rawBuffer s (bytes (xs ++ ys)) = rawBuffer (rawBuffer s (bytes xs)) (bytes ys) := by
  simp [rawBuffer, List.foldl_append]

theorem rawSafe_split {s : State} {xs ys : List U8} (h : rawSafe s (xs ++ ys)) :
    rawSafe s xs ∧ rawSafe (rawBuffer s (bytes xs)) ys := by
  constructor
  · intro pre post heq
    exact h pre (post ++ ys) (by simp [heq, List.append_assoc])
  · intro pre post heq
    have hp := h (xs ++ pre) post (by simp [heq, List.append_assoc])
    rwa [rawBuffer_append] at hp

theorem rawSafe_of_valid {s : RollingAdler32} {xs : List U8} (hs : valid s)
    (hlen : xs.length ≤ 5552) : rawSafe (observe s) xs := by
  intro pre post heq
  obtain ⟨ha, hb⟩ := hs
  apply rawBuffer_fits
  · change s.a.val ≤ 65535
    omega
  · change s.b.val ≤ 65535
    omega
  · simp only [List.length_map]
    rw [heq, List.length_append] at hlen
    omega
  · intro x hx
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
    have := U8.lt_succ_max x
    omega

theorem raw_step_ok (s : RollingAdler32) (x : U8)
    (h : (rawStep (observe s) x.val).1 < word ∧ (rawStep (observe s) x.val).2 < word) :
    ∃ a b : U32,
      (s.a + core.convert.num.FromU32U8.from x) = Result.ok a ∧
      (s.b + a) = Result.ok b ∧
      (a.val, b.val) = rawStep (observe s) x.val := by
  simp only [rawStep, observe, word] at h
  obtain ⟨a, ha, hva⟩ := u32_add_ok s.a (core.convert.num.FromU32U8.from x) (by
    rw [core.convert.num.FromU32U8.from_val_eq]
    exact h.1)
  rw [core.convert.num.FromU32U8.from_val_eq] at hva
  obtain ⟨b, hb, hvb⟩ := u32_add_ok s.b a (by rw [hva]; exact h.2)
  exact ⟨a, b, ha, hb, by simp [rawStep, observe, hva, hvb]⟩

theorem slice_range_ok (s : Slice U8) (i j : Usize)
    (hij : i.val ≤ j.val) (hj : j.val ≤ s.val.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      s {start := i, «end» := j} = .ok t ∧ t.val = s.val.slice i.val j.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  have h₀ : i ≤ j := by simpa only [UScalar.le_equiv] using hij
  have h₁ : j ≤ s.length := by simpa only [UScalar.le_equiv, Slice.length] using hj
  obtain ⟨t, ht, hp⟩ := spec_result_ok
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec {start := i, «end» := j} s h₀ h₁)
  exact ⟨t, ht, hp.1⟩

private def kernelSpec (n : Nat) (f : U32 → U32 → Slice U8 → Result (U32 × U32)) : Prop :=
  ∀ (s : RollingAdler32) (input : Slice U8), input.val.length = n →
    rawSafe (observe s) input.val →
    ∃ a b, f s.a s.b input = .ok (a, b) ∧
      (a.val, b.val) = rawBuffer (observe s) (bytes input.val)

private theorem do1_spec : kernelSpec 1 do1 := by
  intro s input hlen hsafe
  have hi : (0#usize).val < input.length := by simp [Slice.length, hlen]
  obtain ⟨x, hx, hxv⟩ := spec_result_ok (Slice.index_usize_spec input 0#usize hi)
  have hlist : input.val = [x] := by
    have singleton (l : List U8) (h : l.length = 1) : l = [l[0]'(by omega)] := by
      cases l with
      | nil => simp at h
      | cons y ys =>
        have hnil : ys = [] := by simpa using h
        subst ys
        rfl
    change x = input.val[0]'(by omega) at hxv
    rw [hxv]
    exact singleton input.val hlen
  have hfit : _ := hsafe [x] [] (by simpa using hlist)
  obtain ⟨a, b, ha, hb, hout⟩ := raw_step_ok s x (by
    simpa only [List.map_cons, List.map_nil, rawBuffer, List.foldl_cons, List.foldl_nil] using hfit)
  refine ⟨a, b, ?_, ?_⟩
  · simp only [do1, hx, bind_ok, lift, ha, hb]
  · simpa only [hlist, List.map_cons, List.map_nil, rawBuffer, List.foldl_cons, List.foldl_nil] using hout

private def doubleKernel (k n : Usize)
    (f : U32 → U32 → Slice U8 → Result (U32 × U32))
    (a b : U32) (input : Slice U8) : Result (U32 × U32) := do
  let lo ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    input {start := 0#usize, «end» := k}
  let (a', b') ← f a b lo
  let hi ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
    input {start := k, «end» := n}
  f a' b' hi

private theorem doubleKernel_spec (k n : Usize) (hn : n.val = k.val + k.val)
    (f : U32 → U32 → Slice U8 → Result (U32 × U32))
    (hf : kernelSpec k.val f) : kernelSpec n.val (doubleKernel k n f) := by
  intro s input hlen hsafe
  obtain ⟨lo, hlo, hlov⟩ := slice_range_ok input 0#usize k (by simp) (by omega)
  obtain ⟨hi, hhi, hhiv⟩ := slice_range_ok input k n (by omega) hlen.ge
  have hlo' : lo.val = input.val.take k.val := by simpa using hlov
  have hhi' : hi.val = input.val.drop k.val := by
    rw [hhiv, List.slice, ← hlen]
    rw [List.take_of_length_le (by rw [List.length_drop])]
  have hsplit : lo.val ++ hi.val = input.val := by rw [hlo', hhi', List.take_append_drop]
  rw [← hsplit] at hsafe
  obtain ⟨hloSafe, hhiSafe⟩ := rawSafe_split hsafe
  obtain ⟨a, b, hab, habv⟩ := hf s lo (by rw [hlo', List.length_take]; omega) hloSafe
  let mid : RollingAdler32 := ⟨a, b⟩
  have hmid : observe mid = rawBuffer (observe s) (bytes lo.val) := habv
  have hhiSafe' : rawSafe (observe mid) hi.val := by rw [hmid]; exact hhiSafe
  obtain ⟨a', b', hab', habv'⟩ := hf mid hi (by rw [hhi', List.length_drop]; omega) hhiSafe'
  refine ⟨a', b', ?_, ?_⟩
  · simp only [doubleKernel, hlo, bind_ok, hab, hhi]
    exact hab'
  · rw [← hsplit, rawBuffer_append, ← hmid]
    exact habv'

private theorem do2_spec : kernelSpec 2 do2 := by
  exact doubleKernel_spec 1#usize 2#usize (by decide) do1 do1_spec

private theorem do4_spec : kernelSpec 4 do4 := by
  exact doubleKernel_spec 2#usize 4#usize (by decide) do2 do2_spec

private theorem do8_spec : kernelSpec 8 do8 := by
  exact doubleKernel_spec 4#usize 8#usize (by decide) do4 do4_spec

theorem do16_spec : kernelSpec 16 do16 := by
  exact doubleKernel_spec 8#usize 16#usize (by decide) do8 do8_spec

end adler32
