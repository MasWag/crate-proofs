# Verification results — adapted profile

## Local replay on 2026-12-23

The isolated offline run `adapted-vkh0k3ku` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 64 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
This audit covers adapted code and supporting lemmas. Formal equivalence to the release is outside this result.
The local receipt is `.work/runs/adapted-vkh0k3ku/result.json`
(SHA-256 `dbda31ea25716750f605ebaf3fb62264884a1ce0b5ff717d1664076c64ca3822`).

## Earlier evidence

Accepted run: `adapted-edtgia24` (local, ignored `.work/runs/`), 2026-12-15, host and target
`aarch64-apple-darwin`, command `bash scripts/verify.sh --offline --profile adapted`;
`result.json` status `passed` (SHA-256
`c75c8677c627a25040dcdb57ef5057f829414733d2b5dadf313c070205c842ba`). Input fingerprints before and
after were identical; `prepare-source.py --check` passed before and after.

Subjects are adapted functions (value-parameter rewrite with substitutions S1–S7 in
[src/adapted.rs](src/adapted.rs), added as a new module; see [specification.md](specification.md)).
None is a proof of a release API.

## Formal results

- Extraction of `.work/adapted` (release + additions, inventory in
  [adapted-source.json](adapted-source.json)): regenerated `DataEncodingAdapted.lean` equals the
  maintained copy; no `axiom`/`opaque`/`sorry` in the model.
- Audit: 64 theorems ([theorems.json](theorems.json)); transitive axioms only `propext`,
  `Classical.choice`, `Quot.sound`. Contract-level results for the 18 constants:
  - C-ENC-LEN, C-DEC-LEN (`encode_len_consts`, `decode_len_consts`), all 18;
  - C-ENC-MUT (`encode_mut_consts_all`), all 18 including `BASE64_MIME*` (wrapping);
  - C-CANONICAL-FLAG (`is_canonical_consts`) and C-INTERPRET (`interpret_byte_adapted_consts`), all 18;
  - C-ROUNDTRIP, encode then decode, all 18: `encode_decode_roundtrip_consts` (12 constants without
    padding, wrapping or ignored characters), `encode_decode_roundtrip_pad_consts` (BASE32,
    BASE32HEX, BASE64, BASE64URL), `encode_decode_roundtrip_BASE64_MIME(_PERMISSIVE)` (through the
    ignored-character path); and decode of the specification encoding (`decode_roundtrip_*`);
  - C-DEC-MUT-OK, C-DEC-MUT-ERR (strong form), C-DEC-ERR-POS, C-DEC-PARTIAL on arbitrary input
    (`decode_mut_ok_consts`, `decode_mut_err_consts`, `decode_mut_err_pos_consts`,
    `decode_mut_partial_consts`), the 12 constants without padding, wrapping or ignored characters;
  - C-DEC-CANON (`decode_mut_canon_consts`, via M-DEC-CANON `m_dec_canon`), the 6 canonical
    constants; the `encode_mut_adapted` re-encoding part needs `|input| ≤ usize::MAX/512`;
    `m_dec_canon` assumes `|symbols| ≤ 2^bit` (documented rule; `symbols_len_consts`);
  - refutation `de002_refutes_dec_mut_err`: on `BASE64` and input `"!==="` the adapted decoder
    returns `Padding` at 1 where the model (C-DEC-MUT-ERR) requires `Symbol` at 0 (finding DE-002).
  Algorithm-level theorems cover the encoders (with padding and wrapping), the block/multi-block
  decoders on arbitrary digits, `check_trail_a`, `check_pad_a`, `decode_pad_mut_a` (round trip and
  stop at an ignored character) and `decode_wrap_mut_a` with and without ignored characters.
- Not proved: for padded constants and MIME, C-DEC-MUT-OK on arbitrary (non-encoder) input,
  C-DEC-ERR-POS and C-DEC-PARTIAL; the "only if" direction of C-DEC-MUT-IGNORE; C-RFC,
  C-RFC-VECTORS; C-PANIC-ENC-MUT, C-PANIC-DEC-MUT.

## Native observations (not proof)

- Differential test (release build, default features): 122559 comparisons of release vs adapted
  `encode_len`, `decode_len`, `encode_mut`, `decode_mut` (including corrupted/truncated inputs),
  `is_canonical` and `interpret_byte` (all 256 bytes) on all 18 constants agreed.
