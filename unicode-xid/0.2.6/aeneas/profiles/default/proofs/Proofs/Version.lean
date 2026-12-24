import UnicodeXid

/-! Contract D1 on the unchanged release: `UNICODE_VERSION` is `(16, 0, 0)`.

Local restatement of `UnicodeXidContracts.IsUnicodeVersionValue` (adapted
profile, `Spec/Contracts.lean`) with `UnicodeXidSpec.unicodeVersion = (16, 0, 0)`
inlined, as the default specification permits. -/

open Aeneas Aeneas.Std

namespace unicode_xid.proofs

/-- The generated release constant `tables::UNICODE_VERSION`, read as natural
numbers, is `(16, 0, 0)`. -/
theorem unicode_version_spec :
    (tables.UNICODE_VERSION.1.val, tables.UNICODE_VERSION.2.1.val,
      tables.UNICODE_VERSION.2.2.val) = (16, 0, 0) := by
  unfold tables.UNICODE_VERSION
  decide

end unicode_xid.proofs
