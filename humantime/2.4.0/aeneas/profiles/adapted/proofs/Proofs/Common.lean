import HumantimeAdapted
import Spec
import Mathlib.Tactic

/-! Shared views of generated values for the adapted-profile proofs. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

/-- Byte values of a slice (the specification's `⟦s⟧`). -/
def bytes (s : Slice U8) : List Nat := s.val.map (·.val)

@[simp] theorem bytes_length (s : Slice U8) : (bytes s).length = s.length := by
  simp [bytes, Slice.length]

theorem bytes_getElem? (s : Slice U8) {i : Nat} (x : U8) (h : s.val[i]? = some x) :
    (bytes s)[i]? = some x.val := by
  simp [bytes, h]

theorem bytes_at (s : Slice U8) {i : Nat} (hi : i < s.length) :
    at_ (bytes s) i = (s.val[i]'(by simpa [Slice.length] using hi)).val := by
  have hi' : i < s.val.length := by simpa [Slice.length] using hi
  simp [at_, bytes, List.getD, List.getElem?_eq_getElem hi']

end HumantimeProofs
