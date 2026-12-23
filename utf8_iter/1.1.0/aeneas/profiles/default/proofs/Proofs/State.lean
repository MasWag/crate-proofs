import Proofs.Validators

open Aeneas Aeneas.Std
open utf8_iter
open utf8_iter.utf_types.utf8

namespace Utf8Iter

theorem chars_new_spec {H O : Type} (h : handler.Utf8Handler H O) (bytes : Slice U8)
    (state : H) :
    handler.Utf8CharsWithHandler.new h bytes state =
      .ok { remaining := bytes, handler := state } := by
  rfl

theorem chars_as_slice_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : handler.Utf8CharsWithHandler H O) :
    handler.Utf8CharsWithHandler.as_slice h self = .ok self.remaining := by
  rfl

theorem chars_handler_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : handler.Utf8CharsWithHandler H O) :
    handler.Utf8CharsWithHandler.impl.handler h self = .ok self.handler := by
  rfl

theorem indices_new_spec {H O : Type} (h : handler.Utf8Handler H O) (bytes : Slice U8)
    (state : H) :
    indices.Utf8CharIndicesWithHandler.new h bytes state =
      .ok { front_offset := 0#usize, iter := { remaining := bytes, handler := state } } := by
  simp [indices.Utf8CharIndicesWithHandler.new, chars_new_spec]

theorem indices_as_slice_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : indices.Utf8CharIndicesWithHandler H O) :
    indices.Utf8CharIndicesWithHandler.as_slice h self = .ok self.iter.remaining := by
  rfl

theorem indices_handler_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : indices.Utf8CharIndicesWithHandler H O) :
    indices.Utf8CharIndicesWithHandler.handler h self = .ok self.iter.handler := by
  rfl

theorem indices_offset_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : indices.Utf8CharIndicesWithHandler H O) :
    indices.Utf8CharIndicesWithHandler.offset h self = .ok self.front_offset := by
  rfl

theorem chars_clone_spec {H O : Type} (h : handler.Utf8Handler H O)
    (cloner : core.clone.Clone H) (self : handler.Utf8CharsWithHandler H O)
    (cloned : H) (cloneResult : cloner.clone self.handler = .ok cloned) :
    handler.Utf8CharsWithHandler.Insts.CoreCloneClone.clone h cloner self =
      .ok { self with handler := cloned } := by
  simp [handler.Utf8CharsWithHandler.Insts.CoreCloneClone.clone, cloneResult]

theorem indices_clone_spec {H O : Type} (h : handler.Utf8Handler H O)
    (cloner : core.clone.Clone H) (self : indices.Utf8CharIndicesWithHandler H O)
    (cloned : H) (cloneResult : cloner.clone self.iter.handler = .ok cloned) :
    indices.Utf8CharIndicesWithHandler.Insts.CoreCloneClone.clone h cloner self =
      .ok { self with iter := { self.iter with handler := cloned } } := by
  simp [indices.Utf8CharIndicesWithHandler.Insts.CoreCloneClone.clone,
    chars_clone_spec h cloner self.iter cloned cloneResult]

theorem replacement_bytes :
    threeView handler.SEQUENCE_FOR_REPLACEMENT_CHARACTER 239#u8 191#u8 189#u8 := by
  rw [handler.SEQUENCE_FOR_REPLACEMENT_CHARACTER]
  exact ⟨rfl, rfl, rfl⟩

theorem default_error_spec {H O : Type} (h : handler.Utf8Handler H O) (state : H)
    (value : O)
    (onReplacement : ∀ seq, threeView seq 239#u8 191#u8 189#u8 →
      h.three_byte state seq = .ok value) :
    handler.Utf8Handler.error.default h state = .ok value := by
  exact onReplacement _ replacement_bytes

end Utf8Iter
