import Proofs.String

open Aeneas Aeneas.Std toml_writer

namespace WriterStringProof

theorem short_escape_correct (escape : string.Escape) :
    ∃ chosen, string.short_escape escape = Result.ok chosen ∧
      chosen.map (fun bytes => bytes.val.map UScalar.val) =
        WriterSpec.shortEscapeBytes (observeEscape escape) := by
  cases escape <;> exact ⟨_, rfl, rfl⟩

end WriterStringProof
