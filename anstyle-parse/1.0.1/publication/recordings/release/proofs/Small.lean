import Frozen

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace ReleaseProofs

theorem paramsIter : Params_iter_spec := by
  intro p gs h
  exact ⟨_, rfl, rfl, h, Nat.zero_le _, by simp [groupStart]⟩

theorem paramsIntoIter : Params_into_iter_spec := by
  intro p gs h
  exact ⟨_, rfl, rfl, h, Nat.zero_le _, by simp [groupStart]⟩

theorem stateTryFrom : State_try_from_spec := by
  intro raw
  have hall : ∀ n < 256, state.definitions.STATES.val[n]? = stateOfNat n := by decide +kernel
  have h := hall raw.val raw.hBounds
  simp only [state.definitions.State.Insts.CoreConvertTryFromU8U8.try_from, lift, bind_ok,
    core.slice.Slice.get, core.slice.index.Usize.get]

  have hcast : (UScalar.cast .Usize raw).val = raw.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val, hcast, h]
  cases stateOfNat raw.val <;> simp [core.option.Option.ok_or, core.result.ResultShared0TE.copied]

theorem actionTryFrom : Action_try_from_spec := by
  intro raw
  have hall : ∀ n < 256, state.definitions.ACTIONS.val[n]? = actionOfNat n := by decide +kernel
  have h := hall raw.val raw.hBounds
  simp only [state.definitions.Action.Insts.CoreConvertTryFromU8U8.try_from, lift, bind_ok,
    core.slice.Slice.get, core.slice.index.Usize.get]

  have hcast : (UScalar.cast .Usize raw).val = raw.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val, hcast, h]
  cases actionOfNat raw.val <;> simp [core.option.Option.ok_or, core.result.ResultShared0TE.copied]

end ReleaseProofs
