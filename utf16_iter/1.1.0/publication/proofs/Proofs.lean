import Core

open Aeneas Aeneas.Std
open utf16_iter

namespace Utf16Proofs

theorem handler_spec {H Output : Type} (state : handler.Utf16CharsWithHandler H Output) :
    handler.Utf16CharsWithHandler.impl.handler state = .ok state.handler := rfl

theorem indexed_handler_spec {H Output : Type} (state : indices.Utf16CharIndicesWithHandler H Output) :
    indices.Utf16CharIndicesWithHandler.handler state = .ok state.iter.handler := rfl

theorem offset_spec {H Output : Type} (state : indices.Utf16CharIndicesWithHandler H Output) :
    indices.Utf16CharIndicesWithHandler.offset state = .ok state.front_offset := rfl

end Utf16Proofs
