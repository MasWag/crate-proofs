# data-encoding 2.11.1 — adapted-profile contracts

This profile restates contracts of the [default specification](../default/specification.md)
for adapted functions. It adds no new contract and weakens none. It was written by the proof
agent (not the specification author) and only fixes the subject of each contract; the
mathematical model is the unchanged [SpecModel.lean](proofs/SpecModel.lean) (byte-identical
copy of the default profile's file).

## Why an adapted profile

With the unchanged pinned Charon/Aeneas, the release bodies of the core algorithms do not
produce a usable Lean model (`--no-default-features`, `aarch64-apple-darwin`):

- `Encoding::encode_mut`: the `vectorize` closure captures mutable borrows ("ADTs containing
  nested mutable borrows are not supported"); `encode_block` fails ("Could not match the
  contexts") on `iter().enumerate()`/`iter_mut().enumerate()` loops.
- `Encoding::decode_mut`: `chunk_unchecked`/`chunk_mut_unchecked` use raw pointers
  (`from_raw_parts`, only axioms), `check_pad` uses `rev().take_while().count()` (axioms),
  `decode_block` uses `IterMut` instances missing from the Lean library.
- `Encoding::decode_len`, `Encoding::is_canonical`: Aeneas internal error (`sorry` body).
- Every generic helper using the `Static<T: Copy>: Copy` marker trait produces a Lean
  structure with two fields named `coremarkerCopyInst`, which does not compile; this also
  blocks the release `Encoding::encode_len`. `--monomorphize` fails with internal errors.

## Subjects and substitutions

`src/adapted.rs` (added as `pub mod adapted` at the end of `lib.rs` by
`scripts/prepare-source.py`; no release line changes) contains, for each release function
`f`, a function `f_a` with only the substitutions S1–S7 listed in its header:
static dispatch markers replaced by the runtime values they denote (the `dispatch!` panic
for bit widths outside 1..=6 is kept), raw-pointer chunks replaced by checked range
indexing of the same elements, iterator loops replaced by index loops over the same
indices in the same order, `Result` equality replaced by its derived meaning, two
expressions moved into helper functions, and (S6) the private table accessors `sym()`/`val()`
(`try_into().unwrap()` on a 256-byte subslice, which cannot fail) replaced by `sym_a()`/`val_a()`,
which copy the same 256 bytes with `copy_from_slice`; and (S7) the one `.unwrap()` in
`decode_pad_mut` written as the equivalent `match` with `panic!()`. S6/S7 avoid the Aeneas model
of `Result::unwrap`, whose `Debug` instance depends on the library's `core::fmt::Formatter` axiom. The public entry points are
`Encoding::{encode_len, encode_mut, decode_len, decode_mut, is_canonical, interpret_byte}_adapted`.

## Contracts proved here (subjects are adapted functions)

| Default contract | Adapted subject | Domain |
| --- | --- | --- |
| C-ENC-LEN | `encode_len_adapted` | all 18 constants, `len ≤ usize::MAX/512` |
| C-ENC-MUT | `encode_mut_adapted` (`encode_mut_consts_all`; algorithm level `encode_wrap_mut_a_some_spec`) | all 18 constants including `BASE64_MIME*` (wrapping), documented preconditions |
| C-ENC-MUT (algorithm level) | `encode_block_a`, `encode_mut_a`, `encode_pad_a` | bit width 1..6, any symbol table repeating the alphabet, with and without padding |
| C-DEC-LEN | `decode_len_adapted` | all 18 constants, `len ≤ usize::MAX/8` |
| C-CANONICAL-FLAG | `is_canonical_adapted` | all 18 constants |
| C-INTERPRET | `interpret_byte_adapted` | all 18 constants, every byte |
| C-ROUNDTRIP | `encode_mut_adapted` then `decode_mut_adapted`: `encode_decode_roundtrip_consts` (12 constants without padding, wrapping or ignored characters), `encode_decode_roundtrip_pad_consts` (BASE32, BASE32HEX, BASE64, BASE64URL), `encode_decode_roundtrip_BASE64_MIME(_PERMISSIVE)`; decode of the specification encoding: `decode_roundtrip_consts`, `decode_roundtrip_pad_consts`, `decode_roundtrip_BASE64_MIME(_PERMISSIVE)` | all 18 constants; documented buffer lengths; output prefix of length \|x\| equals x |
| C-DEC-MUT-IGNORE (success direction on encoder output) | `decode_mut_adapted` through `decode_wrap_mut_a` with ignored characters (`decode_wrap_mut_a_ignore_roundtrip`) | `BASE64_MIME`, `BASE64_MIME_PERMISSIVE`, input = specification (wrapped) encoding |
| C-DEC-MUT-OK, C-DEC-MUT-ERR (strong form), C-DEC-ERR-POS, C-DEC-PARTIAL | `decode_mut_adapted` (`decode_mut_ok_consts`, `decode_mut_err_consts`, `decode_mut_err_pos_consts`, `decode_mut_partial_consts`) | the 12 constants without padding, wrapping or ignored characters, arbitrary input |
| C-DEC-CANON | `decode_mut_adapted` then the model encoder and `encode_mut_adapted` (`decode_mut_canon_consts`, via M-DEC-CANON `m_dec_canon`) | the 6 canonical constants; the `encode_mut_adapted` part also needs \|input\| ≤ usize::MAX/512; `m_dec_canon` adds `\|symbols\| ≤ 2^bit`, required by the documented Specification rule (2^bit symbols) and checked for the 18 constants |
| C-DEC-MUT-ERR refuted | `de002_refutes_dec_mut_err` | `BASE64`, input `"!==="`: adapted result `Padding` at 1, model `Symbol` at 0 (finding DE-002) |

Not proved in this profile: C-DEC-MUT-OK and the success/failure classification on arbitrary (non-encoder) input, and C-DEC-ERR-POS and C-DEC-PARTIAL, for the padded constants and MIME (the strong form C-DEC-MUT-ERR is refuted for BASE64 by a Lean witness and for BASE32 natively, DE-002); the 'only if' direction of C-DEC-MUT-IGNORE (inputs with ignored characters at arbitrary positions); C-RFC and C-RFC-VECTORS; the panic contracts C-PANIC-ENC-MUT and C-PANIC-DEC-MUT.

## Release correspondence (not checked by Lean)

The correspondence between each `f_a` and the release `f` rests on source review of the
substitutions and on the native differential test `differential/` that compares
`encode_len`, `encode_mut`, `decode_len`, `decode_mut` (including corrupted and truncated
inputs), `is_canonical` and `interpret_byte` (all 256 bytes) with their adapted versions for all 18 constants in one build,
in release mode. This is not a formal equivalence proof. Arithmetic overflow is a failure in
the model, so total-success theorems also show that no overflow occurs under their premises.
