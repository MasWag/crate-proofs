import Lean
import Specs
import IndexedSpecs
open Cesu8
namespace Cesu8.SpecEquivalence
theorem widths (b : Nat) : IndexedSpec.width b = Spec.width b := rfl
theorem units (u : Nat) : IndexedSpec.unitBytes u = Spec.unitBytes u := rfl
theorem utf8Four_eq (c : Nat) (lo : 0x10000 ≤ c) :
  IndexedSpec.utf8Four c = Spec.utf8Scalar c := by
  simp [Spec.utf8Scalar, show ¬ c < 0x10000 by omega]
  rfl
theorem cesuSurrogates_eq (c : Nat) (lo : 0x10000 ≤ c) (v : Spec.Variant) :
  IndexedSpec.cesuSurrogates c = Spec.encodeScalar v c := by
  simp [Spec.encodeScalar, show c ≠ 0 by omega, show ¬ c < 0x10000 by omega]
  rfl

theorem unitsFromOctets (b c : Nat) : IndexedSpec.surrogateUnit b c = Spec.surrogateUnit b c := rfl
theorem scalarFromPair (h l : Nat) : IndexedSpec.pairScalar h l = Spec.pairScalar h l := rfl

def variantMap : IndexedSpec.Variant → Spec.Variant
  | .standard => .standard
  | .java => .java
theorem utf8Scalar_eq (c : Nat) : IndexedSpec.utf8Scalar c = Spec.utf8Scalar c := rfl
theorem encodeScalar_eq (v : IndexedSpec.Variant) (c : Nat) :
  IndexedSpec.encodeScalar v c = Spec.encodeScalar (variantMap v) c := by
  cases v <;> simp [IndexedSpec.encodeScalar, Spec.encodeScalar, variantMap] <;> rfl
theorem utf8Text_eq (s : List Char) : IndexedSpec.utf8 s = Spec.utf8 s := rfl
theorem encodeText_eq (v : IndexedSpec.Variant) (s : List Char) :
  IndexedSpec.encode v s = Spec.encode (variantMap v) s := by
  simp only [IndexedSpec.encode, Spec.encode, encodeScalar_eq]

theorem compatible_iff (v : IndexedSpec.Variant) (text : List Char) :
    IndexedSpec.compatible v text ↔ Spec.compatible (variantMap v) text := by
  cases v <;> simp [IndexedSpec.compatible, Spec.compatible, variantMap]

/-- Compare the byte observations when the remaining iterator slice is empty. -/
theorem fallbackText_iff (v : IndexedSpec.Variant) (input initial finalBytes : List Nat)
    (accepted : Bool) :
    IndexedSpec.fallbackTextResult v input initial finalBytes accepted ↔
      Spec.fallbackResult (variantMap v) input initial finalBytes [] accepted := by
  cases accepted <;> simp [IndexedSpec.fallbackTextResult, Spec.fallbackResult,
    encodeText_eq, utf8Text_eq]

open Lean Elab Command
run_cmd do
  for name in [``widths, ``units, ``utf8Four_eq, ``cesuSurrogates_eq,
      ``unitsFromOctets, ``scalarFromPair, ``utf8Scalar_eq, ``encodeScalar_eq,
      ``utf8Text_eq, ``encodeText_eq, ``compatible_iff, ``fallbackText_iff] do
    for axiomName in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Disallowed axiom in {name}: {axiomName}"
    liftIO <| IO.println s!"SPEC AUDIT OK: {name}"

end Cesu8.SpecEquivalence
