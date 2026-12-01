import Proofs.StepSpec
import Proofs.State

open Aeneas Aeneas.Std utf8_iter
namespace Utf8Iter

abbrev ByteIndices := indices.Utf8CharIndicesWithHandler

theorem indices_initial_bound {H O : Type} (h : handler.Utf8Handler H O)
    (bytes : Slice U8) (callback : H) :
    indices.Utf8CharIndicesWithHandler.new h bytes callback
      ⦃ state => state.front_offset.val + state.iter.remaining.val.length ≤ Usize.max ⦄ := by
  rw [indices_new_spec]
  simp

private theorem head_shape_bound (pos : Nat) (bytes : List U8) :
    (partitionHeadShape pos bytes).1 ≤ bytes.length := by
  cases bytes with
  | nil => simp [partitionHeadShape, Spec.partitionFrom]
  | cons a rest =>
    simp [partitionHeadShape, Spec.partitionFrom_cons, tokenShape, List.length_take]

/-- Interpret the machine index as a mathematical byte offset. -/
def indexed {O : Type} (item : Option (Usize × O)) : Option (Nat × O) :=
  item.map (fun (idx, value) => (idx.val, value))

set_option maxHeartbeats 1000000 in
theorem indices_next_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : ByteIndices H O) (decode : Option (List UInt8) → O)
    (ht : HandlerTotal utf8Payloads h self.iter.handler (fun bs => decode (bs.map (List.map asByte))))
    (bound : self.front_offset.val + self.iter.remaining.val.length ≤ Usize.max) :
    indices.Utf8CharIndicesWithHandler.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Output.next h self
      ⦃ item after => let token := partitionHeadShape self.front_offset.val self.iter.remaining.val
        after.iter.handler = self.iter.handler ∧
        after.iter.remaining.val = self.iter.remaining.val.drop token.1 ∧
        after.front_offset.val = self.front_offset.val + token.1 ∧
        after.front_offset.val + after.iter.remaining.val.length ≤ Usize.max ∧
        indexed item = (decodeShape decode token).map (fun value => (self.front_offset.val, value)) ⦄ := by
  dsimp only [indices.Utf8CharIndicesWithHandler.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Output.next]
  simp only [indices_as_slice_spec]
  step with next_spec h self.iter decode ht self.front_offset.val as ⟨item, after, hh, hs, ho⟩
  have hwidth := head_shape_bound self.front_offset.val self.iter.remaining.val
  set token := partitionHeadShape self.front_offset.val self.iter.remaining.val
  by_cases hz : token.1 = 0
  · simp [decodeShape, hz] at ho
    subst item
    simp [indexed, decodeShape, hh, hs, hz, bound]
  · simp [decodeShape, hz] at ho
    subst item
    have hlen : after.remaining.val.length = self.iter.remaining.val.length - token.1 := by
      rw [hs, List.length_drop]
    step as ⟨taken, htaken⟩
    step as ⟨newOffset, hoffset⟩
    simp [indexed, decodeShape, hh, hs, hz, hoffset]
    scalar_tac

set_option maxHeartbeats 1000000 in
theorem indices_next_back_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : ByteIndices H O) (decode : Option (List UInt8) → O)
    (ht : HandlerTotal utf8Payloads h self.iter.handler (fun bs => decode (bs.map (List.map asByte))))
    (bound : self.front_offset.val + self.iter.remaining.val.length ≤ Usize.max) :
    indices.Utf8CharIndicesWithHandler.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairUsizeClause0_Output.next_back h self
      ⦃ item after => let token := partitionLastShape self.front_offset.val self.iter.remaining.val
        after.iter.handler = self.iter.handler ∧
        after.iter.remaining.val = self.iter.remaining.val.take (self.iter.remaining.val.length - token.1) ∧
        after.front_offset = self.front_offset ∧
        after.front_offset.val + after.iter.remaining.val.length ≤ Usize.max ∧
        indexed item = (decodeShape decode token).map
          (fun value => (self.front_offset.val + (self.iter.remaining.val.length - token.1), value)) ⦄ := by
  dsimp only [indices.Utf8CharIndicesWithHandler.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairUsizeClause0_Output.next_back]
  step with next_back_spec h self.iter decode ht self.front_offset.val as ⟨item, after, hh, hs, ho⟩
  set token := partitionLastShape self.front_offset.val self.iter.remaining.val
  by_cases hz : token.1 = 0
  · simp [decodeShape, hz] at ho
    subst item
    simp [indexed, decodeShape, hh, hs, hz, bound]
  · simp [decodeShape, hz] at ho
    subst item
    simp only [core.option.Option.map_some,
      indices.DoubleEndedIteratorUtf8CharIndicesWithHandlerPairUsizeClause0_Output.next_back.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_OutputPairUsizeClause0_Output,
      indices.DoubleEndedIteratorUtf8CharIndicesWithHandlerPairUsizeClause0_Output.next_back.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_OutputPairUsizeClause0_Output.call_once,
      indices_as_slice_spec, Std.bind_ok]
    have hlen : after.remaining.val.length = self.iter.remaining.val.length - token.1 := by
      rw [hs, List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
    simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    step as ⟨idx, hidx⟩
    simp [indexed, decodeShape, hh, hs, hz, hidx]
    omega

theorem chars_last_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : State H O) (decode : Option (List UInt8) → O)
    (ht : HandlerTotal utf8Payloads h self.handler (fun bs => decode (bs.map (List.map asByte)))) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.last h self
      ⦃ item => item = decodeShape decode (partitionLastShape 0 self.remaining.val) ⦄ := by
  unfold handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.last
  step with next_back_spec h self decode ht 0
  assumption

theorem indices_last_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : ByteIndices H O) (decode : Option (List UInt8) → O)
    (ht : HandlerTotal utf8Payloads h self.iter.handler (fun bs => decode (bs.map (List.map asByte))))
    (bound : self.front_offset.val + self.iter.remaining.val.length ≤ Usize.max) :
    indices.Utf8CharIndicesWithHandler.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Output.last h self
      ⦃ item => let token := partitionLastShape self.front_offset.val self.iter.remaining.val
        indexed item = (decodeShape decode token).map
          (fun value => (self.front_offset.val + (self.iter.remaining.val.length - token.1), value)) ⦄ := by
  unfold indices.Utf8CharIndicesWithHandler.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Output.last
  step with indices_next_back_spec h self decode ht bound
  assumption

end Utf8Iter
