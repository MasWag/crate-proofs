import Proofs.Lookup
import Proofs.TableCertificate

open Aeneas Aeneas.Std Result

namespace UnicodeIdentVerification

/-- The adapted XID_Start lookup succeeds and agrees with Unicode 18.0.0
throughout the Unicode codespace, including numeric surrogate values. -/
theorem is_xid_start_codepoint_spec (ch : U32) (hch : ch.val < 1114112) :
    unicode_ident.is_xid_start_codepoint ch = ok (UnicodeIdentSpec.xidStart ch.val) := by
  rw [UnicodeIdentModel.start_lookup ch hch,
    UnicodeIdentCertificate.xidStart_eq_spec ch.val hch]

/-- The adapted XID_Continue lookup succeeds and agrees with Unicode 18.0.0
throughout the Unicode codespace, including numeric surrogate values. -/
theorem is_xid_continue_codepoint_spec (ch : U32) (hch : ch.val < 1114112) :
    unicode_ident.is_xid_continue_codepoint ch = ok (UnicodeIdentSpec.xidContinue ch.val) := by
  rw [UnicodeIdentModel.continue_lookup ch hch,
    UnicodeIdentCertificate.xidContinue_eq_spec ch.val hch]

end UnicodeIdentVerification
