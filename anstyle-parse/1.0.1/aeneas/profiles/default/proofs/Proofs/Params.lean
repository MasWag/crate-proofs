import Proofs.Common
import Proofs.Groups

/-!
# `Params` and `ParamsIter` contracts (default profile, unchanged release bodies).

Proved: `Params_default_spec`, `Params_clone_spec`, `Params_is_empty_spec`,
`Params_len_counts_values`, `Params_eq_sound`, `ParamsIter_next_spec`.
Refuted with concrete counterexamples: `Params_len_counts_parameters`,
`ParamsIter_size_hint_spec`, `Params_eq_spec`. `paramsSizeHint` states the actual
`size_hint` result and `paramsEq_storage` the actual `eq` result.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse AnstyleParseSpec

namespace AnstyleParseProofs

theorem paramsDefault : Params_default_spec := by
  unfold Params_default_spec
  simp [params.Params.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    ParamsOpen, ParamsRepr]
  exact ⟨rfl, by decide, rfl, rfl⟩

theorem paramsClone : Params_clone_spec := by
  intro p
  simp only [params.Params.Insts.CoreCloneClone.clone]
  rw [cloneArray_eq _ _ (fun _ _ => rfl), cloneArray_eq _ _ (fun _ _ => rfl)]
  simp [bind_ok, lift, core.clone.impls.CloneU8.clone, core.clone.impls.CloneUsize.clone]

theorem paramsNext : ParamsIter_next_spec := by
  intro it gs k hit
  obtain ⟨⟨hne, hlen, hle, hflat, hsub⟩, hk, hidx⟩ := hit
  unfold params.ParamsIter.Insts.CoreIterTraitsIteratorIteratorSharedASliceU16.next
  simp only [params.Params.impl.len, bind_ok]
  cases hg : gs[k]? with
  | none =>
    have hk' : k = gs.length := by
      have := List.getElem?_eq_none_iff.mp hg; omega
    have hge : it.index ≥ it.params.len := by
      have : it.index.val = it.params.len.val := by rw [hidx, hlen, hk', groupStart_length]
      scalar_tac
    simp only [hge, ite_true]
    exact ⟨_, rfl, rfl, rfl, ⟨hne, hlen, hle, hflat, hsub⟩, hk, hidx⟩
  | some g =>
    have hklt : k < gs.length := (List.getElem?_eq_some_iff.mp hg).1
    obtain ⟨hb, hnext, hslice⟩ := flatten_slice_group gs k g hg
    have hlt : groupStart gs k < totalValues gs := groupStart_lt_of_lt gs k hne hklt
    have hnge : ¬ (it.index ≥ it.params.len) := by
      have : it.index.val < it.params.len.val := by rw [hidx, hlen]; exact hlt
      scalar_tac
    simp only [hnge, ite_false]
    have hs := hsub k g hg
    obtain ⟨x, hx, hxv⟩ := Option.map_eq_some_iff.mp hs
    have hix : Array.index_usize it.params.subparams it.index = ok x := by
      simp only [Array.index_usize, Array.getElem?_Usize_eq, hidx, hx]
    have hcast : (UScalar.cast .Usize x).val = g.length := by
      rw [U8.cast_Usize_val_eq, hxv]
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := it.index) (y := UScalar.cast .Usize x)
      (by rw [hcast, hidx]; scalar_tac))
    have hend : i2.val ≤ 32 := by rw [hi2v, hcast, hidx]; omega
    obtain ⟨sl, hsl, hslv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step
      it.params.params { start := it.index, «end» := i2 } (by simp only; scalar_tac) (by simp only; scalar_tac))
    simp only [hix, lift, bind_ok, hi2, hsl]
    refine ⟨_, rfl, rfl, sl, rfl, ?_, ⟨hne, hlen, hle, hflat, hsub⟩, by omega, ?_⟩
    · rw [hslv]
      simp only [List.slice]
      rw [hi2v, hcast, Nat.add_sub_cancel_left, hidx]
      have htake : (List.drop (groupStart gs k) it.params.params.val).take g.length
          = (List.drop (groupStart gs k) (it.params.params.val.take it.params.len.val)).take g.length := by
        rw [List.drop_take, List.take_take]
        congr 1; rw [hlen]; omega
      rw [htake, List.map_take, List.map_drop, hflat, hslice]
    · simp only
      rw [hi2v, hcast, hidx, hnext]


theorem paramsLenCountsValues : Params_len_counts_values := by
  intro p gs h
  exact ⟨p.len, rfl, h.2.1⟩

theorem paramsIsEmpty : Params_is_empty_spec := by
  intro p gs h
  obtain ⟨hne, hlen, _⟩ := h
  simp only [params.Params.is_empty]
  congr 1
  have := totalValues_eq_zero gs hne
  by_cases hg : gs = []
  · subst hg; simp at this; simp [UScalar.eq_equiv, hlen]; rfl
  · have h0 : p.len.val ≠ 0 := by rw [hlen]; exact fun h => hg (this.mp h)
    simp [hg]
    intro h; apply h0; rw [h]

theorem paramsSizeHint (it : params.ParamsIter) (gs : List (List Nat)) (k : Nat) (h : IterAt it gs k) :
    ∃ r : Usize,
      params.ParamsIter.Insts.CoreIterTraitsIteratorIteratorSharedASliceU16.size_hint it
        = ok (r, some r) ∧ r.val = totalValues gs - groupStart gs k := by
  obtain ⟨⟨_, hlen, _⟩, _, hidx⟩ := h
  have hle := groupStart_le gs k
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.sub_spec (x := it.params.len) (y := it.index) (by omega))
  refine ⟨r, ?_, by omega⟩
  simp only [params.ParamsIter.Insts.CoreIterTraitsIteratorIteratorSharedASliceU16.size_hint,
    params.Params.impl.len, bind_ok, hr]

/-- `[[1, 2]]`: one parameter `1` with one subparameter `2`. -/
def p12 : params.Params where
  subparams := Array.from (2#u8 :: List.replicate 31 0#u8) (by simp)
  params := Array.from (1#u16 :: 2#u16 :: List.replicate 30 0#u16) (by simp)
  current_subparams := 0#u8
  len := 2#usize

theorem p12_repr : ParamsRepr p12 [[1, 2]] := by
  refine ⟨by simp, rfl, by decide, ?_, ?_⟩
  · simp [p12]
  · intro i g h
    cases i with
    | zero => simp at h; subst h; simp [p12, groupStart]
    | succ i => simp at h

theorem paramsLen_refuted : ¬ Params_len_counts_parameters := by
  intro h
  obtain ⟨n, hn, hv⟩ := h p12 [[1, 2]] p12_repr
  simp only [params.Params.impl.len, p12] at hn
  have := Result.ok_injective hn
  subst this
  simp at hv

theorem paramsSizeHint_refuted : ¬ ParamsIter_size_hint_spec := by
  intro h
  have hit : IterAt ⟨p12, 0#usize⟩ [[1, 2]] 0 := ⟨p12_repr, by decide, rfl⟩
  obtain ⟨lo, hi, hsh, hlo, _⟩ := h _ _ _ hit
  obtain ⟨r, hr, hrv⟩ := paramsSizeHint _ _ _ hit
  rw [hr] at hsh
  have := Result.ok_injective hsh
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, _⟩ := this
  simp [totalValues, groupStart] at hrv
  simp at hlo
  omega


theorem arrayEq_spec {T : Type} {N : Usize} (inst : core.cmp.PartialEq T T) (a b : Array T N)
    (hNe : ∀ x y, inst.ne x y ⦃ r => r ↔ ¬ (x = y) ⦄) :
    ∃ r, core.array.equality.PartialEqArray.eq inst a b = ok r ∧ (r ↔ a = b) := by
  have heq : core.array.equality.PartialEqArray.eq inst a b
      = core.slice.cmp.PartialEqSlice.eq inst a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (core.slice.cmp.PartialEqSlice.eq_homo_spec inst a.to_slice b.to_slice hNe)
  refine ⟨r, heq ▸ hr, ?_⟩
  rw [hrv, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice, Array.eq_iff]

theorem u8Ne (x y : U8) : core.cmp.PartialEqU8.ne x y ⦃ r => r ↔ ¬ (x = y) ⦄ := by
  simp [spec_ok]
theorem u16Ne (x y : U16) : core.cmp.PartialEqU16.ne x y ⦃ r => r ↔ ¬ (x = y) ⦄ := by
  simp [spec_ok]

theorem paramsEq_storage (p q : params.Params) :
    ∃ r, params.Params.Insts.CoreCmpPartialEqParams.eq p q = ok r ∧
      (r = true ↔ p.current_subparams = q.current_subparams ∧ p.subparams = q.subparams ∧
        p.params = q.params ∧ p.len = q.len) := by
  obtain ⟨r1, h1, h1v⟩ := arrayEq_spec core.cmp.PartialEqU8 p.subparams q.subparams u8Ne
  obtain ⟨r2, h2, h2v⟩ := arrayEq_spec core.cmp.PartialEqU16 p.params q.params u16Ne
  unfold params.Params.Insts.CoreCmpPartialEqParams.eq
  by_cases hc : p.current_subparams = q.current_subparams
  · simp only [hc, ite_true, h1, bind_ok]
    cases r1
    · simp at h1v; simp [h1v]
    · simp at h1v
      simp only [ite_true, h2, bind_ok]
      cases r2
      · simp at h2v; simp [h2v]
      · simp at h2v; simp [h1v, h2v]
  · simp [hc]


theorem paramsEqSound : Params_eq_sound := by
  intro p q gp gq hp hq
  obtain ⟨r, hr, hrv⟩ := paramsEq_storage p q
  refine ⟨r, hr, fun ht => ?_⟩
  obtain ⟨_, hs, hpp, hl⟩ := hrv.mp ht
  obtain ⟨hne, hlen, _, hfl, hsub⟩ := hp
  obtain ⟨hne', hlen', _, hfl', hsub'⟩ := hq
  refine groups_unique gp gq (fun n => (p.subparams.val[n]?).map (·.val)) hne hne' ?_ hsub ?_
  · rw [← hfl, ← hfl', hpp, hl]
  · intro i g hg; rw [hs]; exact hsub' i g hg

/-- The parameter list left behind by `push(1)` followed by `clear()`: no parameters, but
slot 0 still holds the stale value `1` and group length `1`. -/
def pStale : params.Params where
  subparams := Array.from (1#u8 :: List.replicate 31 0#u8) (by simp)
  params := Array.from (1#u16 :: List.replicate 31 0#u16) (by simp)
  current_subparams := 0#u8
  len := 0#usize

/-- `Params::default()`. -/
def pEmpty : params.Params where
  subparams := Array.from (List.replicate 32 0#u8) (by simp)
  params := Array.from (List.replicate 32 0#u16) (by simp)
  current_subparams := 0#u8
  len := 0#usize

theorem pStale_repr : ParamsRepr pStale [] :=
  ⟨by simp, rfl, by decide, by simp [pStale], by simp⟩

theorem pEmpty_repr : ParamsRepr pEmpty [] :=
  ⟨by simp, rfl, by decide, by simp [pEmpty], by simp⟩

theorem paramsEq_refuted : ¬ Params_eq_spec := by
  intro h
  have h1 := h pStale pEmpty [] [] pStale_repr pEmpty_repr
  obtain ⟨r, hr, hrv⟩ := paramsEq_storage pStale pEmpty
  rw [h1] at hr
  have := Result.ok_injective hr
  simp only [decide_true] at this
  subst this
  obtain ⟨_, hs, _⟩ := hrv.mp rfl
  have := congrArg (fun a : Array U8 32#usize => a.val[0]?) hs
  simp [pStale, pEmpty] at this

theorem pEmpty_is_default : params.Params.Insts.CoreDefaultDefault.default = ok pEmpty := by
  simp [params.Params.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, pEmpty]
  refine ⟨?_, ?_, rfl, rfl⟩ <;> (rw [Aeneas.Std.Array.eq_iff]; simp [Aeneas.Std.Array.repeat]) <;> rfl

end AnstyleParseProofs
