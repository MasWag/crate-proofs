import Core

open Aeneas Aeneas.Std
namespace utf8_iter

@[step]
theorem split_first_spec (bytes : Slice U8) :
    handler.split_first bytes ⦃ out =>
      match out with
      | none => bytes.val = []
      | some (byte, tail) => bytes.val = byte :: tail.val ⦄ := by
  dsimp only [handler.split_first]
  split
  · rename_i h
    have h' : bytes.val.length = 0 := by
      simpa using congrArg (fun n : Usize => n.val) h
    simpa using h'
  · rename_i h
    have h' : 0 < bytes.val.length := by scalar_tac
    step*
    rw [i1_post, s_post]
    simpa using List.drop_eq_getElem_cons h'

@[step]
theorem split_last_spec (bytes : Slice U8) :
    handler.split_last bytes ⦃ out =>
      match out with
      | none => bytes.val = []
      | some (byte, init) => bytes.val = init.val ++ [byte] ⦄ := by
  dsimp only [handler.split_last]
  split
  · rename_i h
    have h' : bytes.val.length = 0 := by
      simpa using congrArg (fun n : Usize => n.val) h
    simpa using h'
  · rename_i h
    have h' : 0 < bytes.val.length := by scalar_tac
    step*
    rw [i_post, s_post, List.slice_zero_j]
    have hbound : last.val < bytes.val.length := by scalar_tac
    have hend : last.val + 1 = bytes.val.length := by scalar_tac
    rw [← List.take_succ_eq_append_getElem hbound, hend, List.take_length]

end utf8_iter
