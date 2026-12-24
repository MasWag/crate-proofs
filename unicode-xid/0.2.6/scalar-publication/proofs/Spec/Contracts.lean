/-
Public contracts for unicode-xid 0.2.6 (Unicode 16.0.0), adapted profile.

Written by the specification designer before any proof, independently of the
crate's `src/tables.rs`. The reference predicates come from
`Spec.UnicodeXidSpec`, which `scripts/generate-unicode-spec.py` generates from
the pinned DerivedCoreProperties-16.0.0.txt.

These definitions must not be weakened. Any change to a statement below must
be recorded, with its reason, in the "Change log" section of
`aeneas/profiles/adapted/specification.md`. A syntax-only repair that keeps the
meaning is also recorded there.
-/
import Aeneas
import Spec.UnicodeXidSpec

namespace UnicodeXidContracts

open Aeneas.Std

/-- Required contract for the adapted numeric classifier of
`<char as UnicodeXID>::is_xid_start`.

For every `u32` input `c`, the computation terminates successfully (no panic,
no overflow, no out-of-bounds failure) and returns exactly the Unicode 16.0.0
`XID_Start` membership of the number `c.val`.

The quantifier ranges over all `u32` values, not only Unicode scalars. The
reference property is false for surrogates (U+D800..U+DFFF) and for values
above U+10FFFF (`UnicodeXidSpec.xidStart_false_of_not_scalar`), so on those
inputs the contract requires `.ok false`. The public `char` API only ever
supplies scalar values; `IsXidStartScalarContract` is the restriction to that
domain and follows from this contract (`IsXidStartContract.scalar`). -/
def IsXidStartContract (f : U32 → Result Bool) : Prop :=
  ∀ c : U32, f c = .ok (UnicodeXidSpec.xidStart c.val)

/-- Required contract for the adapted numeric classifier of
`<char as UnicodeXID>::is_xid_continue`: total success over all `u32` inputs
with result equal to Unicode 16.0.0 `XID_Continue` membership of `c.val`
(false, hence `.ok false`, on surrogates and above U+10FFFF). -/
def IsXidContinueContract (f : U32 → Result Bool) : Prop :=
  ∀ c : U32, f c = .ok (UnicodeXidSpec.xidContinue c.val)

/-- Restriction of `IsXidStartContract` to the Rust `char` domain. This is what
the public API needs once the trusted `char` → `u32` boundary is applied. It is
a consequence of the required contract, not a replacement for it. -/
def IsXidStartScalarContract (f : U32 → Result Bool) : Prop :=
  ∀ c : U32, UnicodeXidSpec.IsScalar c.val → f c = .ok (UnicodeXidSpec.xidStart c.val)

/-- Restriction of `IsXidContinueContract` to the Rust `char` domain. -/
def IsXidContinueScalarContract (f : U32 → Result Bool) : Prop :=
  ∀ c : U32, UnicodeXidSpec.IsScalar c.val →
    f c = .ok (UnicodeXidSpec.xidContinue c.val)

theorem IsXidStartContract.scalar {f : U32 → Result Bool}
    (h : IsXidStartContract f) : IsXidStartScalarContract f :=
  fun c _ => h c

theorem IsXidContinueContract.scalar {f : U32 → Result Bool}
    (h : IsXidContinueContract f) : IsXidContinueScalarContract f :=
  fun c _ => h c

/-- The release constant `UNICODE_VERSION : (u64, u64, u64)` denotes
Unicode 16.0.0: its three components, as natural numbers, are
`UnicodeXidSpec.unicodeVersion`. -/
def IsUnicodeVersionValue (v : U64 × U64 × U64) : Prop :=
  (v.1.val, v.2.1.val, v.2.2.val) = UnicodeXidSpec.unicodeVersion

/-- Contract for the generated body of the `UNICODE_VERSION` global (if Aeneas
emits the constant as a `Result`-valued body): it evaluates successfully to a
triple satisfying `IsUnicodeVersionValue`. -/
def IsUnicodeVersionBody (b : Result (U64 × U64 × U64)) : Prop :=
  ∃ v, b = .ok v ∧ IsUnicodeVersionValue v

end UnicodeXidContracts
