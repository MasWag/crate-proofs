import Adler32
import Proofs.Spec

open Aeneas.Std Aeneas.Std.WP

namespace adler32

def observe (s : RollingAdler32) : Adler32Spec.State := (s.a.val, s.b.val)

def valid (s : RollingAdler32) : Prop := s.a.val < 65536 ∧ s.b.val < 65536

theorem base_val : BASE.val = 65521 := by
  unfold BASE
  decide

theorem spec_result_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ out, m = .ok out ∧ p out := by
  cases m using Result.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp h⟩
  | vis effect k => exact False.elim ((WP.spec_vis effect k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem u32_add_ok (x y : U32) (h : x.val + y.val < 4294967296) :
    ∃ z : U32, (x + y) = Result.ok z ∧ z.val = x.val + y.val :=
  spec_result_ok (U32.add_spec (by rw [U32.max_eq]; omega))

theorem u32_sub_ok (x y : U32) (h : y.val ≤ x.val) :
    ∃ z : U32, (x - y) = Result.ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := spec_result_ok (U32.sub_spec h)
  exact ⟨z, hz, hv⟩

theorem u32_mod_base_ok (x : U32) :
    ∃ z : U32, (x % BASE) = Result.ok z ∧ z.val = x.val % Adler32Spec.base := by
  have hbase : BASE.val ≠ 0 := by rw [base_val]; decide
  simpa [Adler32Spec.base, base_val] using spec_result_ok (U32.rem_spec x hbase)

theorem update_spec (s : RollingAdler32) (x : U8) (hs : valid s) :
    ∃ out, RollingAdler32.update s x = .ok out ∧
      observe out = Adler32Spec.step (observe s) x.val := by
  obtain ⟨ha, hb⟩ := hs
  have hx := U8.lt_succ_max x
  obtain ⟨a, ha', hva⟩ := u32_add_ok s.a (core.convert.num.FromU32U8.from x) (by
    rw [core.convert.num.FromU32U8.from_val_eq]; omega)
  obtain ⟨a', hmodA, hva'⟩ := u32_mod_base_ok a
  have hbound : a'.val < 65521 := by rw [hva', Adler32Spec.base]; omega
  obtain ⟨b, hb', hvb⟩ := u32_add_ok s.b a' (by omega)
  obtain ⟨b', hmodB, hvb'⟩ := u32_mod_base_ok b
  refine ⟨⟨a', b'⟩, ?_, ?_⟩
  · simp only [RollingAdler32.update, lift, bind_ok, ha', hmodA, hb', hmodB]
  · simp only [observe, Adler32Spec.step, hvb', hvb, hva', hva,
      core.convert.num.FromU32U8.from_val_eq]

end adler32
