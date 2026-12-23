/-
  The 18 standard constants of the release model and their documented parameters.
  `consts_valid` is the C-CONST-PARAMS bridge: each extracted constant evaluates to a
  byte table that `Valid` accepts for the parameters written independently in
  `SpecModel.lean`. It is closed by kernel evaluation (`decide +kernel`).
-/
import DataEncodingAdapted
import ConstTables
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding

/-- Contents of an `Encoding` as natural numbers. -/
def bytes (e : Slice Std.U8) : List Nat := e.val.map (·.val)

/-- Every public constant paired with the parameters documented in its rustdoc. -/
def consts : List (Result Encoding × DataEncodingSpec.Params) :=
  [(HEXLOWER, DataEncodingSpec.HEXLOWER), (HEXLOWER_PERMISSIVE, DataEncodingSpec.HEXLOWER_PERMISSIVE),
   (HEXUPPER, DataEncodingSpec.HEXUPPER), (HEXUPPER_PERMISSIVE, DataEncodingSpec.HEXUPPER_PERMISSIVE),
   (BASE32, DataEncodingSpec.BASE32), (BASE32_NOPAD, DataEncodingSpec.BASE32_NOPAD),
   (BASE32_NOPAD_NOCASE, DataEncodingSpec.BASE32_NOPAD_NOCASE),
   (BASE32_NOPAD_VISUAL, DataEncodingSpec.BASE32_NOPAD_VISUAL),
   (BASE32HEX, DataEncodingSpec.BASE32HEX), (BASE32HEX_NOPAD, DataEncodingSpec.BASE32HEX_NOPAD),
   (BASE32_DNSSEC, DataEncodingSpec.BASE32_DNSSEC), (BASE32_DNSCURVE, DataEncodingSpec.BASE32_DNSCURVE),
   (BASE64, DataEncodingSpec.BASE64), (BASE64_NOPAD, DataEncodingSpec.BASE64_NOPAD),
   (BASE64_MIME, DataEncodingSpec.BASE64_MIME),
   (BASE64_MIME_PERMISSIVE, DataEncodingSpec.BASE64_MIME_PERMISSIVE),
   (BASE64URL, DataEncodingSpec.BASE64URL), (BASE64URL_NOPAD, DataEncodingSpec.BASE64URL_NOPAD)]

/-- The constants' parameters are exactly the specification's `standard` list. -/
theorem consts_params : consts.map Prod.snd = DataEncodingSpec.standard.map Prod.snd := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_HEXLOWER : HEXLOWER = ok HEXLOWER_IMPL ∧ Valid (bytes HEXLOWER_IMPL) DataEncodingSpec.HEXLOWER = true :=
  ⟨by unfold HEXLOWER; simp [Encoding.internal_new], by unfold HEXLOWER_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_HEXLOWER_PERMISSIVE : HEXLOWER_PERMISSIVE = ok HEXLOWER_PERMISSIVE_IMPL ∧ Valid (bytes HEXLOWER_PERMISSIVE_IMPL) DataEncodingSpec.HEXLOWER_PERMISSIVE = true :=
  ⟨by unfold HEXLOWER_PERMISSIVE; simp [Encoding.internal_new], by unfold HEXLOWER_PERMISSIVE_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_HEXUPPER : HEXUPPER = ok HEXUPPER_IMPL ∧ Valid (bytes HEXUPPER_IMPL) DataEncodingSpec.HEXUPPER = true :=
  ⟨by unfold HEXUPPER; simp [Encoding.internal_new], by unfold HEXUPPER_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_HEXUPPER_PERMISSIVE : HEXUPPER_PERMISSIVE = ok HEXUPPER_PERMISSIVE_IMPL ∧ Valid (bytes HEXUPPER_PERMISSIVE_IMPL) DataEncodingSpec.HEXUPPER_PERMISSIVE = true :=
  ⟨by unfold HEXUPPER_PERMISSIVE; simp [Encoding.internal_new], by unfold HEXUPPER_PERMISSIVE_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32 : BASE32 = ok BASE32_IMPL ∧ Valid (bytes BASE32_IMPL) DataEncodingSpec.BASE32 = true :=
  ⟨by unfold BASE32; simp [Encoding.internal_new], by unfold BASE32_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32_NOPAD : BASE32_NOPAD = ok BASE32_NOPAD_IMPL ∧ Valid (bytes BASE32_NOPAD_IMPL) DataEncodingSpec.BASE32_NOPAD = true :=
  ⟨by unfold BASE32_NOPAD; simp [Encoding.internal_new], by unfold BASE32_NOPAD_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32_NOPAD_NOCASE : BASE32_NOPAD_NOCASE = ok BASE32_NOPAD_NOCASE_IMPL ∧ Valid (bytes BASE32_NOPAD_NOCASE_IMPL) DataEncodingSpec.BASE32_NOPAD_NOCASE = true :=
  ⟨by unfold BASE32_NOPAD_NOCASE; simp [Encoding.internal_new], by unfold BASE32_NOPAD_NOCASE_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32_NOPAD_VISUAL : BASE32_NOPAD_VISUAL = ok BASE32_NOPAD_VISUAL_IMPL ∧ Valid (bytes BASE32_NOPAD_VISUAL_IMPL) DataEncodingSpec.BASE32_NOPAD_VISUAL = true :=
  ⟨by unfold BASE32_NOPAD_VISUAL; simp [Encoding.internal_new], by unfold BASE32_NOPAD_VISUAL_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32HEX : BASE32HEX = ok BASE32HEX_IMPL ∧ Valid (bytes BASE32HEX_IMPL) DataEncodingSpec.BASE32HEX = true :=
  ⟨by unfold BASE32HEX; simp [Encoding.internal_new], by unfold BASE32HEX_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32HEX_NOPAD : BASE32HEX_NOPAD = ok BASE32HEX_NOPAD_IMPL ∧ Valid (bytes BASE32HEX_NOPAD_IMPL) DataEncodingSpec.BASE32HEX_NOPAD = true :=
  ⟨by unfold BASE32HEX_NOPAD; simp [Encoding.internal_new], by unfold BASE32HEX_NOPAD_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32_DNSSEC : BASE32_DNSSEC = ok BASE32_DNSSEC_IMPL ∧ Valid (bytes BASE32_DNSSEC_IMPL) DataEncodingSpec.BASE32_DNSSEC = true :=
  ⟨by unfold BASE32_DNSSEC; simp [Encoding.internal_new], by unfold BASE32_DNSSEC_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE32_DNSCURVE : BASE32_DNSCURVE = ok BASE32_DNSCURVE_IMPL ∧ Valid (bytes BASE32_DNSCURVE_IMPL) DataEncodingSpec.BASE32_DNSCURVE = true :=
  ⟨by unfold BASE32_DNSCURVE; simp [Encoding.internal_new], by unfold BASE32_DNSCURVE_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE64 : BASE64 = ok BASE64_IMPL ∧ Valid (bytes BASE64_IMPL) DataEncodingSpec.BASE64 = true :=
  ⟨by unfold BASE64; simp [Encoding.internal_new], by unfold BASE64_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE64_NOPAD : BASE64_NOPAD = ok BASE64_NOPAD_IMPL ∧ Valid (bytes BASE64_NOPAD_IMPL) DataEncodingSpec.BASE64_NOPAD = true :=
  ⟨by unfold BASE64_NOPAD; simp [Encoding.internal_new], by unfold BASE64_NOPAD_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE64_MIME : BASE64_MIME = ok BASE64_MIME_IMPL ∧ Valid (bytes BASE64_MIME_IMPL) DataEncodingSpec.BASE64_MIME = true :=
  ⟨by unfold BASE64_MIME; simp [Encoding.internal_new], by unfold BASE64_MIME_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE64_MIME_PERMISSIVE : BASE64_MIME_PERMISSIVE = ok BASE64_MIME_PERMISSIVE_IMPL ∧ Valid (bytes BASE64_MIME_PERMISSIVE_IMPL) DataEncodingSpec.BASE64_MIME_PERMISSIVE = true :=
  ⟨by unfold BASE64_MIME_PERMISSIVE; simp [Encoding.internal_new], by unfold BASE64_MIME_PERMISSIVE_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE64URL : BASE64URL = ok BASE64URL_IMPL ∧ Valid (bytes BASE64URL_IMPL) DataEncodingSpec.BASE64URL = true :=
  ⟨by unfold BASE64URL; simp [Encoding.internal_new], by unfold BASE64URL_IMPL; decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_BASE64URL_NOPAD : BASE64URL_NOPAD = ok BASE64URL_NOPAD_IMPL ∧ Valid (bytes BASE64URL_NOPAD_IMPL) DataEncodingSpec.BASE64URL_NOPAD = true :=
  ⟨by unfold BASE64URL_NOPAD; simp [Encoding.internal_new], by unfold BASE64URL_NOPAD_IMPL; decide +kernel⟩

/-- C-CONST-PARAMS: every constant is an `Encoding` whose table is `Valid` for its
documented parameters. -/
theorem consts_valid : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧ Valid (bytes e) p.2 = true := by
  intro p hp
  simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, valid_HEXLOWER⟩
  · exact ⟨_, valid_HEXLOWER_PERMISSIVE⟩
  · exact ⟨_, valid_HEXUPPER⟩
  · exact ⟨_, valid_HEXUPPER_PERMISSIVE⟩
  · exact ⟨_, valid_BASE32⟩
  · exact ⟨_, valid_BASE32_NOPAD⟩
  · exact ⟨_, valid_BASE32_NOPAD_NOCASE⟩
  · exact ⟨_, valid_BASE32_NOPAD_VISUAL⟩
  · exact ⟨_, valid_BASE32HEX⟩
  · exact ⟨_, valid_BASE32HEX_NOPAD⟩
  · exact ⟨_, valid_BASE32_DNSSEC⟩
  · exact ⟨_, valid_BASE32_DNSCURVE⟩
  · exact ⟨_, valid_BASE64⟩
  · exact ⟨_, valid_BASE64_NOPAD⟩
  · exact ⟨_, valid_BASE64_MIME⟩
  · exact ⟨_, valid_BASE64_MIME_PERMISSIVE⟩
  · exact ⟨_, valid_BASE64URL⟩
  · exact ⟨_, valid_BASE64URL_NOPAD⟩

end DataEncodingProofs
