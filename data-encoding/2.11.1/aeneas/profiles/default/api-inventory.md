# data-encoding 2.11.1 public API inventory and status

Per public method: tool, subject and status. "Release body" = proved on the unchanged release
body (Aeneas default profile). "Adapted (Aeneas)" = proved on the disclosed value-parameter
rewrite `aeneas/profiles/adapted/src/adapted.rs` (correspondence by review and native
differential testing, not a formal equivalence proof). "Fork (Creusot)" = proved on the
annotation-only Creusot fork `creusot/src/lib.rs`. Contract ids refer to
[specification.md](specification.md). "18 constants" = the documented constants
`HEXLOWER` … `BASE64URL_NOPAD`, bridged to the specification by `consts_valid`.

| Method | Tool | Status | Theorem / reason |
| --- | --- | --- | --- |
| `Character::is_symbol`, `is_padding`, `is_ignored`, `is_invalid` | Aeneas | Proved, release body | `character_is_*` (C-CHAR-*), all inputs |
| `Encoding::bit_width` | Aeneas | Proved, release body | `bit_width_consts` (C-BITWIDTH), 18 constants |
| `Encoding::encode_align` | Aeneas | Proved, release body | `encode_align_consts` (C-ALIGN), 18 constants |
| derived `PartialEq::eq` / `Clone::clone` for `DecodeKind`, `DecodeError`, `DecodePartial`, `Character`, `Encoding` | Aeneas | Proved, release body | `*_eq`, `*_clone` (structural; no spec contract) |
| `Encoding::interpret_byte` | Aeneas | Proved, adapted (S6 accessor) | `interpret_byte_adapted_consts` (C-INTERPRET), 18 constants, all bytes. The release-body proof (`interpret_byte_consts` in the default profile) needs the Aeneas library axiom `core::fmt::Formatter` (via `Result::unwrap`'s `Debug` in `val()`), rejected by the audit |
| `Encoding::is_canonical` | Aeneas | Proved, adapted | `is_canonical_consts` (C-CANONICAL-FLAG), 18 constants; release body: Aeneas internal error |
| `Encoding::encode_len` | Aeneas | Proved, adapted | `encode_len_consts` (C-ENC-LEN), 18 constants; release body: `Static` trait emits non-compiling Lean |
| `Encoding::decode_len` | Aeneas | Proved, adapted | `decode_len_consts` (C-DEC-LEN), 18 constants incl. exact Length position; release body: Aeneas internal error |
| `Encoding::encode_mut` | Aeneas | Proved, adapted, all 18 constants incl. `BASE64_MIME*` (wrapping) | `encode_mut_consts_all` (C-ENC-MUT); release body: closure with mutable borrows, iterator loops, raw-pointer chunks |
| `Encoding::decode_mut` | Aeneas | Proved, adapted: round trip (C-ROUNDTRIP) for all 18 constants (`encode_decode_roundtrip_consts`, `_pad_consts`, `_BASE64_MIME*`); C-DEC-MUT-IGNORE success direction on encoder output for MIME; C-DEC-MUT-OK/ERR/ERR-POS/PARTIAL on arbitrary input for the 12 constants without padding, wrapping or ignored characters; C-DEC-CANON for the 6 canonical constants. Refuted: C-DEC-MUT-ERR (strong form), Lean witness for BASE64 (`de002_refutes_dec_mut_err`), BASE32 natively ( [DE-002](../../../verification/findings/DE-002.md)). Unproved: C-DEC-MUT-OK on arbitrary input, C-DEC-ERR-POS, C-DEC-PARTIAL for padded and MIME encodings; 'only if' of C-DEC-MUT-IGNORE; C-RFC/C-RFC-VECTORS; C-PANIC-DEC-MUT | release body: raw pointers, iterator axioms, internal error in `decode_len` |
| `Specification::new`, `Default for Specification` | Creusot | Proved, fork | C-SPEC-NEW / C-SPEC-DEFAULT (`creusot/results.md`) |
| `BitOrder` derived `PartialEq`/`Clone`/`Eq` | Creusot | Proved, fork | derived (structural) |
| `Encoding::encode_mut_str` | — | Excluded | result built with `from_utf8_unchecked` (unsafe cast; axiom in Aeneas, unmodelled in Creusot); bytes equal `encode_mut`'s |
| `Encoding::encode_write`, `encode_write_buffer`, `encode_display`, `impl Display for Display` | — | Excluded | output through `core::fmt::Write`/`Formatter`, not modelled by either tool |
| `Display`/`Debug` impls, `std::error::Error` impls | — | Excluded | formatter output / `dyn Error` not modelled |
| `Encoding::encode`, `decode`, `encode_append`, `new_encoder`, `Encoder::{append, finalize}`, `Drop for Encoder`, `Encoding::specification` | — | Unproved | Aeneas: `alloc` makes the table a `Cow<'static, [u8]>` (not translated) and uses `String::from_utf8_unchecked`/`as_mut_vec`; Creusot: the release does not load (missing `DeepModel`, constant visibility) and the bodies depend on the unverified encode/decode chain |
| `Specification::encoding` | — | Unproved; undocumented rejections found natively ([DE-003](../../../verification/findings/DE-003.md), [DE-004](../../../verification/findings/DE-004.md)) | table construction over `String`/`Vec`; not attempted in Creusot this round |
| derived `Clone`/`Debug` of `Specification`, `Wrap`, `Translate`, `SpecificationError`, `Encoder`, `Display` | — | Excluded/unproved | `Debug`: formatter; `Clone` of `String` fields not attempted |
| `Encoding::internal_new`, `internal_implementation`, public field, `InternalEncoding` | — | Excluded (hidden API) | `#[doc(hidden)]`, outside the specification's domain; soundness note [DE-005](../../../verification/findings/DE-005.md) |
| the 18 constants | Aeneas | Bridged | `consts_valid` (C-CONST-PARAMS) in both Aeneas profiles |
