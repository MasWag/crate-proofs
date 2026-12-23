import Bytes

open Aeneas Aeneas.Std Result ControlFlow
open clap_lex.byte_core

namespace ClapLex.Byte

def IsLong : List U8 → Prop
  | a :: b :: _ :: _ => a = 45#u8 ∧ b = 45#u8
  | _ => False

def IsShort : List U8 → Prop
  | a :: b :: _ => a = 45#u8 ∧ b ≠ 45#u8
  | _ => False

private theorem usize_eq_val (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩

theorem is_empty_spec (arg : Slice U8) :
    ∃ out, is_empty arg = .ok out ∧ (out = true ↔ arg.val = []) := by
  refine ⟨_, rfl, ?_⟩
  simp [usize_eq_val]

theorem is_stdio_spec (arg : Slice U8) :
    ∃ out, is_stdio arg = .ok out ∧ (out = true ↔ arg.val = [45#u8]) := by
  unfold is_stdio
  generalize ha : arg.val = xs
  rcases xs with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;>
    simp [usize_eq_val, ha, Slice.index_usize]

theorem is_escape_spec (arg : Slice U8) :
    ∃ out, is_escape arg = .ok out ∧ (out = true ↔ arg.val = [45#u8, 45#u8]) := by
  unfold is_escape
  generalize ha : arg.val = xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    simp [usize_eq_val, ha, Slice.index_usize]
  split
  all_goals simp_all
  all_goals grind [UScalar.eq_of_val_eq]

theorem is_long_spec (arg : Slice U8) :
    ∃ out, is_long arg = .ok out ∧ (out = true ↔ IsLong arg.val) := by
  unfold is_long
  generalize ha : arg.val = xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    simp [UScalar.lt_equiv, ha, Slice.index_usize, IsLong]
  split
  all_goals simp_all
  all_goals grind [UScalar.eq_of_val_eq]

theorem is_short_spec (arg : Slice U8) :
    ∃ out, is_short arg = .ok out ∧ (out = true ↔ IsShort arg.val) := by
  unfold is_short
  generalize ha : arg.val = xs
  rcases xs with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;>
    simp [UScalar.lt_equiv, ha, Slice.index_usize, IsShort]
  split
  all_goals simp_all
  all_goals grind [UScalar.eq_of_val_eq]

private theorem total_ok {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ out, m = .ok out ∧ P out := by
  cases m using Result.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp h⟩
  | vis effect k => exact False.elim ((WP.spec_vis effect k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem short_remainder_spec (arg : Slice U8) :
    ∃ out, short_remainder arg = .ok out ∧
      match out with
      | none => ¬ IsShort arg.val
      | some remainder => IsShort arg.val ∧ remainder.val = arg.val.drop 1 := by
  apply total_ok
  obtain ⟨b, hb, hshort⟩ := is_short_spec arg
  unfold short_remainder
  simp only [hb, bind_ok]
  cases b with
  | false => simpa using hshort
  | true =>
    have hlen : 2 ≤ arg.length := by
      generalize ha : arg.val = xs at hshort ⊢
      rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all [IsShort]
    simp only [ite_true, Slice.index_SliceIndexRangeFromUsizeSliceInst]
    apply WP.spec_bind
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        { start := 1#usize } arg (by change 1 ≤ arg.length; omega))
    intro remainder h
    rw [WP.spec_ok]
    exact ⟨hshort.mp rfl, h.1⟩

/-- Without a separator the flag is the entire suffix. With a separator
    the flag is the prefix before its first occurrence. -/
def SplitAtEquals : List U8 → List U8 → Option (List U8) → Prop
  | bytes, flag, none => bytes = flag ∧ 61#u8 ∉ flag
  | bytes, flag, some value => bytes = flag ++ 61#u8 :: value ∧ 61#u8 ∉ flag

private theorem long_loop_spec (arg : Slice U8) (harg : 2 ≤ arg.length) :
    long_parts_loop arg 2#usize ⦃ out =>
      SplitAtEquals (arg.val.drop 2) out.1.val (out.2.map (·.val)) ⦄ := by
  let inv (i : Usize) : Prop :=
    2 ≤ i.val ∧ i.val ≤ arg.length ∧
      61#u8 ∉ (arg.val.drop 2).take (i.val - 2)
  unfold long_parts_loop
  apply loop.spec_decr_nat (fun i : Usize => arg.length - i.val) inv
  · intro i hi
    obtain ⟨hbegin, hlimit, hprefix⟩ := hi
    dsimp only [long_parts_loop.body]
    split
    · rename_i hlt
      have hbound : i.val < arg.length := by simpa [UScalar.lt_equiv] using hlt
      have hmax : i.val + (1#usize).val ≤ UScalar.max .Usize := by
        have hcap := Slice.length_ineq arg
        scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec arg i hbound)
      intro byte hbyte
      split
      · rename_i heq
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
          Slice.index_SliceIndexRangeFromUsizeSliceInst]
        apply WP.spec_bind
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
            { start := 2#usize, «end» := i } arg
            (by simpa [UScalar.le_equiv] using hbegin) hlimit)
        intro flag hn
        apply WP.spec_bind (UScalar.add_spec hmax)
        intro j hj
        have hj' : j.val = i.val + 1 := by simpa using hj
        apply WP.spec_bind
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            { start := j } arg (by change j.val ≤ arg.length; omega))
        intro value hv
        simp only [WP.spec_ok, Option.map_some, SplitAtEquals]
        have hname : flag.val = (arg.val.drop 2).take (i.val - 2) := hn.1
        have hvalue : value.val = arg.val.drop (i.val + 1) := by simpa [hj'] using hv.1
        refine ⟨?_, hname ▸ hprefix⟩
        rw [hname, hvalue, ← heq, hbyte]
        have hdrop : (arg.val.drop 2).drop (i.val - 2) = arg.val.drop i.val := by
          rw [List.drop_drop, show 2 + (i.val - 2) = i.val by omega]
        rw [List.getElem_cons_drop hbound, ← hdrop, List.take_append_drop]
      · rename_i hne
        apply WP.spec_bind (UScalar.add_spec hmax)
        intro j hj
        have hj' : j.val = i.val + 1 := by simpa using hj
        simp only [WP.spec_ok]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        have htail : i.val - 2 < (arg.val.drop 2).length := by
          rw [List.length_drop]
          change i.val - 2 < arg.length - 2
          omega
        have hget : (arg.val.drop 2)[i.val - 2] = byte := by
          rw [List.getElem_drop, hbyte]
          congr 1
          omega
        rw [show j.val - 2 = (i.val - 2) + 1 by omega,
          List.take_succ_eq_append_getElem htail, hget]
        simpa [hprefix] using Ne.symm hne
    · rename_i hnotlt
      have hend : i.val = arg.length := by
        have hn : ¬ i.val < arg.length := by
          simpa only [UScalar.lt_equiv, Slice.len_val] using hnotlt
        omega
      simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst]
      apply WP.spec_bind
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
          { start := 2#usize } arg (by simpa using harg))
      intro flag hn
      simp only [WP.spec_ok, Option.map_none, SplitAtEquals]
      have hname : flag.val = arg.val.drop 2 := hn.1
      refine ⟨hname.symm, ?_⟩
      rwa [hend, ← List.length_drop, List.take_of_length_le (Nat.le_refl _), ← hname] at hprefix
  · simpa [inv] using harg

theorem long_parts_spec (arg : Slice U8) :
    ∃ out, long_parts arg = .ok out ∧
      match out with
      | none => ¬ IsLong arg.val
      | some (flag, value) =>
        IsLong arg.val ∧
          SplitAtEquals (arg.val.drop 2) flag.val (value.map (·.val)) := by
  apply total_ok
  obtain ⟨b, hb, hlong⟩ := is_long_spec arg
  unfold long_parts
  simp only [hb, bind_ok]
  cases b with
  | false => simpa using hlong
  | true =>
    have hlen : 2 ≤ arg.length := by
      generalize ha : arg.val = xs at hlong ⊢
      rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all [IsLong]
    simp only [ite_true]
    apply WP.spec_bind (long_loop_spec arg hlen)
    intro out ho
    rcases out with ⟨flag, value⟩
    exact (WP.spec_ok _).mpr ⟨hlong.mp rfl, ho⟩

end ClapLex.Byte
