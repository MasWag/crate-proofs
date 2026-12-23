import Mime
import SpecModel

/-!
# Default-profile proofs: unchanged release bodies of mime 0.3.18

Each theorem states the exact total-success result of a release body extracted
unchanged into `Generated/<target>/Mime.lean`, as required by contracts D1–D7 of
`../specification.md`. Every statement is an equation `f x = ok y`, which is the
`∃ out, f x = ok out ∧ out = y` form of the contracts.
-/

open Aeneas Aeneas.Std Result
open MimeSpecModel

namespace MimeDefaultProofs

set_option maxRecDepth 100000 in
/-- The 256 entries of the release `TOKEN_MAP` are exactly RFC 7230 `tchar`. -/
theorem token_map_tchar : ∀ i : Fin 256, mime.parse.TOKEN_MAP.val[i.val]! = isTchar i.val := by
  unfold mime.parse.TOKEN_MAP
  decide

/-- A total-correctness WP statement with a point postcondition is an equation. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {y : α} (h : m ⦃ r => r = y ⦄) : m = ok y := by
  cases hm : m with
  | ret out => have := (WP.spec_ok out).mp (hm ▸ h); rw [this]
  | div => exact False.elim (WP.spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((WP.spec_vis e k).mp (hm ▸ h))

/-- D1: `parse::is_token` (private helper) accepts exactly RFC 7230 `tchar`. -/
theorem is_token_eq (c : U8) : mime.parse.is_token c = ok (isTchar c.val) := by
  apply eq_ok_of_spec
  unfold mime.parse.is_token
  have hc : c.val < 256 := by scalar_tac
  step as ⟨i, hi⟩
  have hlen : mime.parse.TOKEN_MAP.length = 256 := by simp [Array.length]
  have hi' : i.val < mime.parse.TOKEN_MAP.length := by rw [hlen]; scalar_tac
  apply WP.spec_mono (Array.index_usize_spec mime.parse.TOKEN_MAP i hi')
  intro r hr
  have := token_map_tchar ⟨c.val, hc⟩
  simp only at this
  rw [hr, ← this]
  have hcv : i.val = c.val := by simp [hi]
  have hlt : c.val < mime.parse.TOKEN_MAP.val.length := by simp [Array.length] at hlen ⊢; scalar_tac
  simp only [hcv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- D2: `parse::is_restricted_quoted_char` (private helper). -/
theorem is_restricted_quoted_char_eq (c : U8) :
    mime.parse.is_restricted_quoted_char c = ok (isRestrictedQuoted c.val) := by
  unfold mime.parse.is_restricted_quoted_char isRestrictedQuoted
  by_cases h1 : c > 31#u8
  · have h1' : 31 < c.val := by scalar_tac
    by_cases h2 : c.val = 127
    · have : c = 127#u8 := UScalar.eq_of_val_eq (by simp [h2])
      simp [h1, this, h2]
    · have : c ≠ 127#u8 := fun e => h2 (by simp [e])
      simp [h1, this, h2, h1']
  · have : ¬ 31 < c.val := by scalar_tac
    simp [h1, this]

/-- D3: `Name::as_str` returns the name's source. -/
theorem name_as_str_eq (n : mime.Name) : mime.Name.as_str n = ok n.source := rfl

/-- D3: `<Name as AsRef<str>>::as_ref` returns the name's source. -/
theorem name_as_ref_eq (n : mime.Name) :
    mime.Name.Insts.CoreConvertAsRefStr.as_ref n = ok n.source := rfl

/-- D4: derived `Clone for Name` returns its input. -/
theorem name_clone_eq (n : mime.Name) : mime.Name.Insts.CoreCloneClone.clone n = ok n := rfl

/-- D4: derived `Clone for MimeIter` returns an identical iterator. -/
theorem mime_iter_clone_eq (it : mime.MimeIter) :
    mime.MimeIter.Insts.CoreCloneClone.clone it = ok it := by
  unfold mime.MimeIter.Insts.CoreCloneClone.clone
  simp [core.clone.impls.CloneUsize.clone, core.clone.impls.CloneShared.clone, lift]

/-- D5: `MimeIter::new` starts at position 0 over the given string. -/
theorem mime_iter_new_eq (s : Str) : mime.parse.MimeIter.new s = ok { pos := 0#usize, source := s } := rfl

/-- D6: `<FromStrError as Error>::description` is the fixed text "mime parse error". -/
theorem from_str_error_description_eq (e : mime.FromStrError) :
    mime.FromStrError.Insts.CoreErrorError.description e = ok (toStr "mime parse error") := rfl

/-- D7: `Mime::params` maps the parameter representation to the iterator state. -/
theorem mime_params_eq (m : mime.Mime) :
    mime.Mime.impl.params m = ok (match m.params with
      | .Utf8 _ => .Utf8
      | .Custom _ v => .Custom m.source ⟨alloc.vec.Vec.deref v, 0⟩
      | .None => .None) := by
  unfold mime.Mime.impl.params
  cases m.params <;> simp [core.slice.Slice.iter]

end MimeDefaultProofs
