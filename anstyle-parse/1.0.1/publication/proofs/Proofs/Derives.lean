import Proofs.Common
import Proofs.Params

/-!
# Derived `Default`/`Clone`/`PartialEq` for `State`, `Action`, `AsciiParser`; `Clone` for `Parser`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse AnstyleParseSpec

namespace AnstyleParseProofs

theorem stateDefault : State_default_spec := rfl
theorem stateClone : State_clone_spec := fun _ => rfl
theorem stateEq : State_eq_spec := by
  intro s t; cases s <;> cases t <;> rfl

theorem actionDefault : Action_default_spec := rfl
theorem actionClone : Action_clone_spec := fun _ => rfl
theorem actionEq : Action_eq_spec := by
  intro s t; cases s <;> cases t <;> rfl

theorem asciiParserDefault : AsciiParser_default_spec := rfl
theorem asciiParserClone : AsciiParser_clone_spec := fun _ => rfl
theorem asciiParserEq : AsciiParser_eq_spec := fun _ _ => rfl

theorem parserClone : Parser_clone_spec := by
  intro C cl hcl p
  simp only [Parser.Insts.CoreCloneClone.clone]
  rw [cloneArray_eq _ _ (fun _ _ => rfl), cloneArray_eq _ _ (fun _ _ => rfl), paramsClone]
  simp [bind_ok, lift, hcl, alloc.vec.CloneVec.clone]
  rw [sliceClone_eq _ _ (fun _ _ => rfl)]
  simp [bind_ok, state.definitions.State.Insts.CoreCloneClone.clone]

end AnstyleParseProofs
