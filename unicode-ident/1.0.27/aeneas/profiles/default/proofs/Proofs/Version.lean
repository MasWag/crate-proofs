import UnicodeVersion

open Aeneas Aeneas.Std

namespace UnicodeIdentVerification

/-- The public constant extracted directly from the locked release source. -/
theorem unicode_version : unicode_ident.tables.UNICODE_VERSION = (18#u8, 0#u8, 0#u8) := by
  unfold unicode_ident.tables.UNICODE_VERSION
  rfl

end UnicodeIdentVerification
