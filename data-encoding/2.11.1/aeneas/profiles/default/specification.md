# data-encoding 2.11.1 — default-profile specification

The specification author wrote this document and the executable model
[proofs/SpecModel.lean](proofs/SpecModel.lean) before any proof work. The sources were
[RFC 4648](https://www.rfc-editor.org/rfc/rfc4648) (§§3–8, §10) and the rustdoc of the
release source restored unchanged at `.work/source/src/lib.rs`. The model does not use the
implementation's private tables, helper functions or internal byte layout. Proof work,
API classification and independent review are separate roles. The proof agent may mark a
contract as excluded, blocked or refuted. It may not weaken a contract or the model to
match the implementation. Where the documentation is ambiguous, this document records the
reading chosen, and the [candidate findings](#candidate-findings-for-the-proof-agent)
list the points to check.

## 1. Scope and feature selection

| Selection | APIs | Notes |
| --- | --- | --- |
| `--no-default-features` (no `alloc`, `InternalEncoding = &'static [u8]`) | `Encoding::{encode_len, encode_align, encode_mut, encode_mut_str, decode_len, decode_mut, bit_width, interpret_byte, is_canonical}`, `Character::{is_symbol, is_padding, is_ignored, is_invalid}`, the 18 constants, `DecodeKind`, `DecodeError`, `DecodePartial` | Expected extraction target. These contracts are the core of the profile. |
| same, `core::fmt` | `Encoding::{encode_write, encode_write_buffer, encode_display}`, `impl Display for Display<'_>`, `DecodeKind`/`DecodeError` `Display` | Generic over `core::fmt::Write`/`Formatter`. Contracts are given below; the proof agent will probably exclude them. |
| `alloc` (and `std`) | `Encoding::{encode, encode_append, new_encoder, decode, specification}`, `Encoder::{append, finalize}` and its `Drop`, `Specification::{new, encoding}`, `Default for Specification`, `BitOrder`, `Translate`, `Wrap`, `SpecificationError`, `std::error::Error` impls | `InternalEncoding = Cow<'static, [u8]>`. A separate feature selection. The contracts are written so the proof agent can classify them. |

The target is the release `lib.rs`, unchanged. A contract proved on adapted source must say
so and must keep release correspondence as a separate obligation (repository `AGENTS.md`).

### Which `Encoding` values are in scope

`Encoding` has a public field marked `#[doc(hidden)]`, and `internal_new` is a public
`const fn` marked `#[doc(hidden)]`. The documented ways to obtain an `Encoding` are the 18
constants and `Specification::encoding`. The contracts quantify over:

- **D-CONST**: the 18 constants, with documented parameters `P_K` from §4. This is the
  domain under `--no-default-features`.
- **D-SPEC** (`alloc` only): every `e` with `s.encoding() = Ok e`, with parameters
  `params(s)` read off the `Specification` fields.

An `Encoding` built through the hidden constructor or field from arbitrary bytes is out of
scope (see F-HIDDEN). A proof may introduce a representation invariant `Valid e` and an
abstraction `α e : Params` in order to state the contracts once, generically. It then also
owes the bridge **C-CONST-PARAMS**: for every constant `K`, `Valid K ∧ α K = P_K`, where
`P_K` is the table in §4 and not a value read back from the constant's bytes. For
`alloc`, it owes **C-SPEC-ENCODING-OK**. The model never refers to `α`'s byte layout.

## 2. Conventions

- **Bytes and symbols.** A byte string is `List Nat` with every element `< 256`. An
  encoded string is the `List Nat` of its ASCII codes. For a Rust slice `s : Slice U8`,
  write `⟦s⟧ = s.val.map (·.val)`.
- **Total success.** Every contract has the shape: under the stated preconditions,
  `∃ out, f args = ok out ∧ Post out`. A Rust `Err(..)` is an `ok` outcome carrying that
  value. Under the preconditions, a panic, an arithmetic overflow or an out-of-bounds index
  makes the contract false. For `&mut [u8]` arguments, `out` includes the final contents of
  the buffer as returned by Aeneas.
- **Preconditions are documented ones only.** They are (a) the documented panic conditions
  of the function or of a function it is documented to call, and (b) the domain restriction
  D-CONST/D-SPEC. No convenience premise such as "the input is canonical" or "the length is
  small" may be added, except for the documented `usize::MAX / 512` and `usize::MAX / 8`
  limits.
- **`usize`.** `Usize.max` is the platform value. The documented limits are
  `len ≤ usize::MAX / 512` (`encode_len`) and `len ≤ usize::MAX / 8` (`decode_len`). The
  docs also give the 32-bit and 64-bit numerals. These are the same values and need no
  separate premise.
- **Refutation statements** (`R-*`) are statements of the form `f args = ok v` where `v`
  contradicts a sentence of the docs, or where the docs promise something the code may not
  do. Each one is a hypothesis to prove or disprove on the extracted code. It is never
  silently dropped.

## 3. Mathematical model (independent of the implementation)

The Lean names are in namespace `DataEncodingSpec` in
[proofs/SpecModel.lean](proofs/SpecModel.lean). The file needs only Lean core and compiles
with `lean SpecModel.lean` on v4.35.0.

### 3.1 Parameters (`Params`)

`bit` (b ∈ {1,…,6}), `msb : Bool`, `symbols : List Nat` (2^b distinct ASCII codes;
symbol `i` has value `i`), `pad : Option Nat`, `ctb : Bool` (`check_trailing_bits`),
`ignore : List Nat`, `wrap : Option (width, separator)`, and `translateFrom`/`translateTo`.
These mirror the `Specification` fields documented on the `Specification` struct.
`Params.ctbEff = ctb || 8 % b == 0`: the field "is ignored when unnecessary (i.e. for
base2, base4, and base16)". `Params.ignored = ignore ++ separator`: separator characters
are ignored when decoding. The `Specification` theory section says "the wrapping separator
characters must be ignored", and BASE64_MIME's specification, which lists no `ignore`,
still decodes CRLF-wrapped text.

### 3.2 Blocks (RFC 4648 §§4, 6, 8; crate "Padding" section: blocks of lcm(8, N) bits)

| b | `encLen b` = lcm(8,b)/8 bytes | `decLen b` = lcm(8,b)/b symbols |
| --- | --- | --- |
| 1 | 1 | 8 |
| 2 | 1 | 4 |
| 3 | 3 | 8 |
| 4 | 1 | 2 |
| 5 | 5 | 8 |
| 6 | 3 | 4 |

### 3.3 Bit order and group values

- `msb = true` (RFC 4648, `BitOrder::MostSignificantFirst`): each byte contributes its 8
  bits most significant first to a single bit stream. Each group of `b` consecutive
  stream bits is a value read most significant bit first (`groupValue true`).
- `msb = false` (`BitOrder::LeastSignificantFirst`): each byte contributes its bits least
  significant first, and the first bit of a group is the least significant bit of its value
  (`groupValue false`). Equivalently, the output is the base-2^b digits of the
  little-endian base-256 number, least significant digit first. Model checks: the BitOrder
  rustdoc (`msb → "01010011"`, `lsb → "11001010"` for `0b01010011`) and BASE32_DNSCURVE
  (`[0x64, 0x88] ↔ "4321"`).

### 3.4 Encoding

- `encodeBlock b msb symbols blk` (`|blk| ≤ encLen b`): take the `8·|blk|` bits, append zero
  bits up to the next multiple of `b`, and emit `ceilDiv (8·|blk|) b` symbols, one per
  group. This is RFC 4648 §4/§6 "bits are added (on the right) to form an integral number
  of 6-bit (5-bit) groups", with zero pad bits as in §3.5.
- `encode b msb symbols pad input`: cut `input` into blocks of `encLen b` bytes (only the
  last may be short), encode each, and when `pad = some p` complete each block's output
  with `p` up to `decLen b` symbols. This is RFC 4648 §4 cases (1)–(3) and §6 cases
  (1)–(5). Without padding, it equals the whole-stream encoding `encodeStream`, which the
  model checks exhaustively on 3-byte and 5-byte inputs.
- `wrap width sep s`: if `width = 0` or `sep = []`, return `s` unchanged ("Wrapping is
  disabled if null" / "if empty"). Otherwise cut `s` into lines of `width` encoded
  characters (padding characters count, the last line may be shorter) and append `sep`
  after every line, the last line included. The rustdoc of the `Specification` wrap example
  says "Note that the output always ends with the separator." (`"Hey you"` with width 8 and
  separator `" "` gives `"SGV5IHlv dQ== "`). The model gives `[]` for an empty `s`, because
  there is no line to terminate. This is a reading choice; see F-WRAP-EMPTY.
- `Params.encode P x = wrap? (encode P.bit P.msb P.symbols P.pad x)`.

### 3.5 Closed-form lengths (`Params.encodedLen`)

- No padding: `encodedLenBase b n = ⌈8n / b⌉`.
- Padding: `encodedLenPad b n = ⌈n / encLen b⌉ · decLen b`.
- Wrapping: `encodedLenWrap width |sep| L = L + |sep| · ⌈L / width⌉`, where `L` is the
  unwrapped length.
- `Params.align` (`encode_align`): `encLen b` without wrapping, and
  `width / decLen b · encLen b` (input bytes per full line) with wrapping.

### 3.6 Decoding (ignore-free core, `decode`; full model `Params.decode`/`Params.decodeOpt`)

- **Valid unpadded length**: `validUnpadLen b l ⇔ (l·b) mod 8 < b`. This is equivalent to
  `∃ k, ⌈8k/b⌉ = l`, i.e. `l` is the length of some unpadded encoding.
- **Unpadded** (`pad = none`): if `|s|` is not valid, the result is `Length` at
  `greatestValidUnpad b |s|`, the greatest valid length `≤ |s|`. Otherwise the first
  character that is not a symbol gives `Symbol` at its index. Otherwise the symbol values
  form a bit stream of `|s|·b` bits. The first `⌊|s|·b/8⌋` bytes are the output. The
  remaining `(|s|·b) mod 8 < b` bits are the trailing bits, all inside the last character.
  If `ctbEff` holds and a trailing bit is 1, the result is `Trailing` at `|s| − 1`, "the
  first character containing non-zero trailing bits".
- **Padded** (`pad = some p`): if `decLen b ∤ |s|`, the result is `Length` at
  `⌊|s|/decLen b⌋·decLen b`. Otherwise `s` is a sequence of blocks of `decLen b`
  characters. The crate documents concatenated padded inputs as accepted, for example
  `"AA==AA=="` gives `[0, 0]` and `"Qg==aXQ="` gives `"Bit"`. For each block, let `L` be
  its length minus its maximal run of trailing `p`. The errors, in order of position, are:
  a non-symbol at index `< L` (including a `p` before the run) gives `Symbol`; then `L = 0`
  or `¬validUnpadLen b L` gives `Padding` at the block's first padding character (offset
  `L`), "the first padding character of the first padding of invalid length"; then the
  unpadded rule on the first `L` characters gives `Trailing`. The first failing block
  decides the result. Otherwise the result is the concatenation of the block outputs.
- **Error choice.** "This position is always a valid input position and represents the
  first encountered error." The model reads "first" as least position, with `Length`
  decided first, because it depends on the length only. The crate-level table shows
  `AAB → Length(0)`, even though a later reading could be `Trailing`. All seven rows of
  the crate-level decoding table are model checks.
- **Translation**: `Params.translate` maps `translateFrom[j] ↦ translateTo[j]` before
  decoding ("The first character of the `from` field is translated to the first character
  of the `to` field").
- **Ignored characters** (only BASE64_MIME*): `Params.decodeOpt` translates, removes the
  characters in `Params.ignored`, and decodes. It is a success-only model; error kinds and
  positions for encodings with ignored characters are not modelled exactly (C-DEC-ERR-POS
  still applies).
- `Params.decodeLen len` (`decode_len`):
  - padded: `ok (⌊len/decLen⌋·encLen)` when `decLen ∣ len` or characters are ignored,
    else `lengthErr (⌊len/decLen⌋·decLen)`;
  - unpadded: `ok ⌊len·b/8⌋` when `validUnpadLen b len` or characters are ignored, else
    `lengthErr (greatestValidUnpad b len)`.

  The rustdoc says "the [position] is the greatest valid input length" and "maximum
  decoded length". The model check `decode_len bounds the decoded length` covers the
  maximum.

### 3.7 Character classification (`Params.classify`, `interpret_byte`)

After translation, a character `c` is `symbol v` if `symbols[v] = c`, else `padding` if
`pad = some c`, else `ignored` if `c ∈ Params.ignored`, else `invalid`. Bytes `≥ 128` are
`invalid`. The `Character` rustdoc reads: "a byte can either be a symbol of that encoding
(with a value within the number of symbols of that encoding), a padding character, an
ignored character, or an invalid character".

### 3.8 Canonicity flag (`Params.canonical`)

`ctbEff ∧ pad = none ∧ ignore = [] ∧ wrap = none ∧ translateFrom = []`. This follows the
`is_canonical` rustdoc list ("not canonical if … trailing bits are not checked / padding is
used / characters are ignored / characters are translated"; wrapping adds ignored
characters) and the theory section ("All these extensions make the encoding not
canonical"). The rustdoc states only the "not canonical if" direction. The model takes the
list as exhaustive, as the theory section's sufficient condition for canonicity ("trailing
bits must be checked and if V(i) is defined then S(V(i)) is equal to i") implies.

## 4. The 18 standard encodings

These parameters come from each constant's rustdoc "This encoding is a static version of:"
block. Fields not set there have the `Specification::new()` defaults: MSB-first,
`check_trailing_bits = true`, no padding, no ignore, no wrap, no translation.
Lean: `DataEncodingSpec.<NAME>`; the list is `standard`.

| Constant | b | Order | Symbols | Pad | ctb | Ignore (effective) | Wrap | Translate from → to | `canonical` | `align` | Standard (doc claim) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| HEXLOWER | 4 | MSB | `0123456789abcdef` | — | (n/a) | — | — | — | true | 1 | none (lowercase base16) |
| HEXLOWER_PERMISSIVE | 4 | MSB | `0123456789abcdef` | — | (n/a) | — | — | `ABCDEF` → `abcdef` | false | 1 | none |
| HEXUPPER | 4 | MSB | `0123456789ABCDEF` | — | (n/a) | — | — | — | true | 1 | **RFC 4648 §8** ("compliant", base16) |
| HEXUPPER_PERMISSIVE | 4 | MSB | `0123456789ABCDEF` | — | (n/a) | — | — | `abcdef` → `ABCDEF` | false | 1 | encoding as §8; decoding is an extension |
| BASE32 | 5 | MSB | `A…Z2…7` | `=` | true | — | — | — | false | 5 | **RFC 4648 §6** ("conforms") |
| BASE32_NOPAD | 5 | MSB | `A…Z2…7` | — | true | — | — | — | true | 5 | §6 alphabet, padding omitted (§3.2) |
| BASE32_NOPAD_NOCASE | 5 | MSB | `A…Z2…7` | — | true | — | — | `a…z` → `A…Z` | false | 5 | none |
| BASE32_NOPAD_VISUAL | 5 | MSB | `A…Z2…7` | — | true | — | — | `01l8` → `OIIB` | false | 5 | none |
| BASE32HEX | 5 | MSB | `0…9A…V` | `=` | true | — | — | — | false | 5 | **RFC 4648 §7** ("conforms") |
| BASE32HEX_NOPAD | 5 | MSB | `0…9A…V` | — | true | — | — | — | true | 5 | §7 alphabet, padding omitted |
| BASE32_DNSSEC | 5 | MSB | `0…9a…v` | — | true | — | — | `A…V` → `a…v` | false | 5 | RFC 5155 ("conforms") |
| BASE32_DNSCURVE | 5 | **LSB** | `0123456789bcdfghjklmnpqrstuvwxyz` | — | true | — | — | `BCDFGHJKLMNPQRSTUVWXYZ` → lowercase | false | 5 | DNSCurve ("conforms") |
| BASE64 | 6 | MSB | `A…Za…z0…9+/` | `=` | true | — | — | — | false | 3 | **RFC 4648 §4** ("conforms") |
| BASE64_NOPAD | 6 | MSB | `A…Za…z0…9+/` | — | true | — | — | — | true | 3 | §4 alphabet, padding omitted |
| BASE64_MIME | 6 | MSB | `A…Za…z0…9+/` | `=` | true | `\r\n` (from wrap) | 76, `\r\n` | — | false | 57 | RFC 2045 ("does not exactly conform") |
| BASE64_MIME_PERMISSIVE | 6 | MSB | `A…Za…z0…9+/` | `=` | **false** | `\r\n` (from wrap) | 76, `\r\n` | — | false | 57 | RFC 2045 ("does not exactly conform") |
| BASE64URL | 6 | MSB | `A…Za…z0…9-_` | `=` | true | — | — | — | false | 3 | **RFC 4648 §5** ("conforms") |
| BASE64URL_NOPAD | 6 | MSB | `A…Za…z0…9-_` | — | true | — | — | — | true | 3 | §5 alphabet, padding omitted |

**Testable conformance claims.** The crate-level docs say "The HEXUPPER, BASE32, BASE32HEX,
BASE64, and BASE64URL predefined encodings conform to RFC4648", and the per-constant links
point to §8, §6, §7, §4 and §5. The model's `encode` with these parameters is the
RFC 4648 encoding, and the §10 vectors are checked in the model. On the code, the claim
becomes **C-RFC** (§5.3): encoding is exactly `Params.encode`, and decoding accepts exactly
the RFC encodings when restricted to inputs with padding only at the end. RFC 5155, DNSCurve
and RFC 2045 conformance is not claimed beyond the documented parameters and examples.

## 5. Contracts

`K` ranges over D-CONST, with parameters `P = P_K` from §4. Every contract also applies to
D-SPEC with `P = params(s)` when the proof agent proves it generically. "Ignore-free" means
`P.ignored = []`, which holds for every constant except the two MIME ones.

### 5.1 Core, no-alloc

| Id | Function | Preconditions | Postcondition (inside `∃ out, f … = ok out ∧ …`) |
| --- | --- | --- | --- |
| **C-BITWIDTH** | `Encoding::bit_width(&K)` | — | `out = P.bit` |
| **C-INTERPRET** | `Encoding::interpret_byte(&K, c)` | any `c : u8` | `out = Symbol{value = v}` iff `P.classify c = .symbol v`, and likewise `Padding`, `Ignored`, `Invalid` |
| **C-CHAR-IS-SYMBOL** | `Character::is_symbol(ch)` | — | `out = Some v` iff `ch = Symbol{value = v}`, else `None` |
| **C-CHAR-IS-PADDING** | `Character::is_padding(ch)` | — | `out = true` iff `ch = Padding` |
| **C-CHAR-IS-IGNORED** | `Character::is_ignored(ch)` | — | `out = true` iff `ch = Ignored` |
| **C-CHAR-IS-INVALID** | `Character::is_invalid(ch)` | — | `out = true` iff `ch = Invalid` |
| **C-CANONICAL-FLAG** | `Encoding::is_canonical(&K)` | — | `out = P.canonical` |
| **C-ALIGN** | `Encoding::encode_align(&K)` | — | `out = P.align` |
| **C-ENC-LEN** | `Encoding::encode_len(&K, len)` | `len ≤ usize::MAX / 512` | `out = P.encodedLen len` (the value fits in `usize`) |
| **C-ENC-MUT** | `Encoding::encode_mut(&K, input, output)` | `|input| ≤ usize::MAX / 512` (documented limit of `encode_len`, which `encode_mut` is documented to compare against); `|output| = P.encodedLen |input|` | final `⟦output⟧ = P.encode ⟦input⟧` |
| **C-ENC-MUT-STR** | `Encoding::encode_mut_str(&K, input, output)` | as C-ENC-MUT | as C-ENC-MUT, and the returned `&str` has bytes `⟦output⟧`, all `< 128` (so valid UTF-8). "It is guaranteed that `output` and the return value only differ by their type": same length and contents. Pointer identity is outside the Lean model. |
| **C-DEC-LEN** | `Encoding::decode_len(&K, len)` | `len ≤ usize::MAX / 8` | `P.decodeLen len = .ok m → out = Ok m`; `P.decodeLen len = .lengthErr q → out = Err(DecodeError{position = q, kind = Length})` |
| **C-DEC-MUT-OK** | `Encoding::decode_mut(&K, input, output)`, ignore-free `K` | `|input| ≤ usize::MAX / 8`; `P.decodeLen |input| = .ok m` (documented panic otherwise); `|output| = m` | if `P.decode ⟦input⟧ = .ok x` then `out = (Ok n, output')` with `n = |x| ≤ m` and `⟦output'⟧.take n = x` |
| **C-DEC-MUT-ERR** | same | same | if `P.decode ⟦input⟧ = .err k q` then `out = (Err p, _)` with `p.error = {kind = k, position = q}` and `k ≠ Length` (docs: Length "may be returned only if the encoding allows ignored characters"). *Strong form; see F-ERR-ORDER.* |
| **C-DEC-ERR-POS** | `decode_mut`, every `K` (MIME included) | as C-DEC-MUT-OK | if `out = (Err p, _)`: `p.error.position < |input|` ("always a valid input position"); `Symbol → P.classify input[pos]` is not `symbol _`; `Padding → P.classify input[pos] = padding`; `Trailing → P.classify input[pos] = symbol _` and `P.ctbEff`; `Length →` K has ignored characters. For ignore-free `K`: `out` is `Err` iff `P.decode ⟦input⟧` is `.err`. *Weak form, independent of error priority.* |
| **C-DEC-PARTIAL** | `decode_mut`, every `K` | as C-DEC-MUT-OK | if `out = (Err p, output')`: `p.read ≤ p.error.position`; `P.decodeLen p.read = .ok m'` and `p.written ≤ m'`; `P.decodeOpt (⟦input⟧.take p.read) = some (⟦output'⟧.take p.written)` ("The `read` first bytes of the input have been successfully decoded to the `written` first bytes of the output") |
| **C-DEC-MUT-IGNORE** | `decode_mut`, `K ∈ {BASE64_MIME, BASE64_MIME_PERMISSIVE}` | as C-DEC-MUT-OK (here `decodeLen` is always `ok`) | `out = (Ok n, output')` iff `P.decodeOpt ⟦input⟧ = some x`, and then `n = |x|` and `⟦output'⟧.take n = x` |

### 5.2 Documented panics (behaviour outside the preconditions)

| Id | Statement |
| --- | --- |
| **C-PANIC-ENC-MUT** | `|input| ≤ usize::MAX/512 ∧ |output| ≠ P.encodedLen |input| → encode_mut(&K, input, output) = fail _` ("Panics if the `output` length does not match …"). The same holds for `encode_mut_str`. |
| **C-PANIC-DEC-MUT** | `|input| ≤ usize::MAX/8 ∧ (P.decodeLen |input| = .lengthErr _ ∨ (P.decodeLen |input| = .ok m ∧ |output| ≠ m)) → decode_mut(&K, input, output) = fail _` |

Nothing is claimed above the `usize::MAX/512` and `usize::MAX/8` limits. The docs say only
"may panic" there.

### 5.3 Compositional contracts (code contracts plus model lemmas)

| Id | Statement |
| --- | --- |
| **C-ROUNDTRIP** | For every `K` and `x` with `|x| ≤ usize::MAX/512`, `encode_mut` followed by `decode_mut` on a buffer of length `decode_len(encode_len |x|)` succeeds with `Ok |x|`, and the prefix equals `x` ("encoding followed by decoding gives the initial data"). Follows from C-ENC-MUT, C-DEC-LEN, C-DEC-MUT-OK / C-DEC-MUT-IGNORE and M-ROUNDTRIP. |
| **C-DEC-CANON** | For `K` with `is_canonical(K) = true`, i.e. HEXLOWER, HEXUPPER, BASE32_NOPAD, BASE32HEX_NOPAD, BASE64_NOPAD and BASE64URL_NOPAD: if `decode_mut` returns `Ok n` on `input`, then `encode_mut` of the decoded prefix reproduces `⟦input⟧` exactly ("decoding followed by encoding gives the initial data"). Follows from M-DEC-CANON. |
| **C-RFC** | For HEXUPPER, BASE32, BASE32HEX, BASE64 and BASE64URL: `encode_mut` produces the RFC 4648 encoding (the model is that encoding). `decode_mut` accepts every RFC encoding `s` of `x` and returns `x`, and when `s` has padding only in its last block, accepts it only if `s` is the RFC encoding of the result (M-DEC-CANON-PAD). |
| **C-RFC-VECTORS** | Concrete instances on the extracted code: RFC 4648 §10 vectors (`""`, `f`, `fo`, `foo`, `foob`, `fooba`, `foobar`) for BASE64, BASE32, BASE32HEX and HEXUPPER, in both directions, and the crate-level decoding table for BASE64 (`AAB=` gives `Trailing(2)`, `AA\nB=` gives `Length(4)`, `AAB` and `AAA` give `Length(0)`, `A\rA\nB=` gives `Length(4)`, `-_\r\n` gives `Symbol(0)`, `AA==AA==` gives `[0,0]`). |

### 5.4 Model lemmas (pure Lean, about `SpecModel.lean` only)

These are proof obligations on the model. The `#guard`/`decide` checks in the file are
evidence for them on small domains; they are not proofs.

| Id | Statement |
| --- | --- |
| **M-ENC-LEN** | `(P.encode x).length = P.encodedLen x.length` |
| **M-ASCII** | for every constant, every element of `P.encode x` is `< 128` |
| **M-STREAM** | `encode b msb sy none x = encodeStream b msb sy x`, block decomposition with `b ∣ 8·encLen b` |
| **M-ROUNDTRIP** | `P.decodeOpt (P.encode x) = some x`, and for ignore-free `P`, `P.decode (P.encode x) = .ok x`. Requires the documented `Specification` validity: distinct ASCII symbols, padding and separator not symbols, translation sources not symbols, padding or ignored characters. |
| **M-DEC-CANON** | `P.canonical → P.decode s = .ok x → P.encode x = s` |
| **M-DEC-CANON-PAD** | `P.pad = some p`, `P.ctbEff`, no translation and no ignore: `P.decode s = .ok x` and `p` occurs only in the last `decLen` block of `s` imply `P.encode x = s` |
| **M-DEC-SUCCESS** | ignore-free, translation-free, `ctbEff`: unpadded, `P.decode s = .ok x ↔ s = P.encode x`; padded, `P.decode s = .ok x ↔ ∃ xs, s = (xs.map P.encode).flatten ∧ x = xs.flatten` (concatenated inputs) |
| **M-PAD-CONCAT** | padded `P`: `P.decode (P.encode x ++ P.encode y) = .ok (x ++ y)` |
| **M-ALIGN-CONCAT** | `P.align ∣ |x| → P.encode (x ++ y) = P.encode x ++ P.encode y` (the documented chunking rule) |
| **M-ALIGN-MIN** | `0 < a < P.align → ∃ x y, |x| = a ∧ P.encode (x ++ y) ≠ P.encode x ++ P.encode y` ("minimum alignment") |
| **M-DEC-LEN-MAX** | `P.decodeOpt s = some x → P.decodeLen |s| = .ok m → |x| ≤ m`; equality for unpadded ignore-free `P` |
| **M-LEN-ERR** | `P.decodeLen l = .lengthErr q → q < l ∧ P.decodeLen q` is `ok`, and no `q < q' ≤ l` is `ok` |

### 5.5 `alloc` APIs

| Id | Function | Preconditions | Postcondition |
| --- | --- | --- | --- |
| **C-ENCODE** | `Encoding::encode(&e, x)` | `|x| ≤ usize::MAX/512` | `String` with bytes `P.encode ⟦x⟧` |
| **C-ENC-APPEND** | `Encoding::encode_append(&e, x, out)` | `|x| ≤ usize::MAX/512`; allocation succeeds | new `out` bytes = old bytes `++ P.encode ⟦x⟧` |
| **C-ENCODER** | `new_encoder`, `Encoder::append`ⁿ, then `finalize`/drop | total length within the limit | appended text = `P.encode (x₁ ++ … ++ xₙ)` ("equivalent … to first concatenate all the input and then use `encode_append`"; "will not introduce padding or wrapping between inputs") |
| **C-DECODE** | `Encoding::decode(&e, s)` | `|s| ≤ usize::MAX/8` | `Ok x ↔` (ignore-free: `P.decode ⟦s⟧ = .ok x`; MIME: `P.decodeOpt ⟦s⟧ = some x`); on `Err d`: `d` is `decode_len`'s `Length` error, or `decode_mut`'s `p.error` (C-DEC-MUT-ERR / C-DEC-ERR-POS) |
| **C-SPEC-NEW** | `Specification::new()` | — | empty symbols, `MostSignificantFirst`, `check_trailing_bits = true`, `padding = None`, empty ignore, wrap `{0, ""}`, translate `{"", ""}` |
| **C-SPEC-DEFAULT** | `Specification::default()` | — | `= Specification::new()` |
| **C-SPEC-ENCODING-OK** | `Specification::encoding(&s)` | the documented validity of `s`: symbol count in {2,4,8,16,32,64}, ASCII, unique; padding ASCII, not a symbol; ignore ASCII, not symbols or padding; wrap width a multiple of `decLen b` (or wrapping disabled), separator ASCII, not symbols or padding; `|translate.from| = |translate.to|`, `from` ASCII and not already assigned, `to` ASCII and assigned | `Ok e` and `e` satisfies every §5.1 contract with `P = params(s)` |
| **C-SPEC-ENCODING-ERR** | same | `s` violates one of the documented conditions above | `Err _` |
| **C-CONST-SPEC** | each constant | — | `K = spec_K.encoding().unwrap()` (the rustdoc `assert_eq!` of each constant) |
| **C-SPEC-OF** | `Encoding::specification(&e)` | — | `params(e.specification())` denotes the same encoding as `P`; the effective ignore set includes separator characters |
| **C-SPEC-ROUNDTRIP** | `e.specification().encoding()` | — | `= Ok e` (`Encoding: PartialEq`) |
| **C-BITORDER-EX** | BitOrder rustdoc example | — | binary MSB/LSB encodings of `0b01010011` are `"01010011"`/`"11001010"` |

### 5.6 Formatting and IO (likely excluded)

| Id | Function | Contract |
| --- | --- | --- |
| **C-ENC-WRITE** | `encode_write(&e, x, w)` | if every `w.write_str` succeeds, the concatenation of the written strings is `P.encode ⟦x⟧` and the result is `Ok(())`. The first writer error is returned. |
| **C-ENC-WRITE-BUFFER** | `encode_write_buffer(&e, x, w, buf)` | precondition `|buf| ≥ 510` (documented panic); otherwise as C-ENC-WRITE |
| **C-DISPLAY** | `format!("{}", e.encode_display(x))` | `= encode(x)` (rustdoc example) |
| — | `Display for DecodeKind`/`DecodeError`/`SpecificationError`, `std::error::Error` impls, derived `Debug`/`Clone`/`PartialEq` | no functional contract (formatting, dyn Error, derives) |

### 5.7 Refutation statements (hypotheses)

| Id | Statement to prove or disprove on the code | Doc sentence at stake |
| --- | --- | --- |
| **R-WRAP-EMPTY** | `encode_len(&BASE64_MIME, 0) = ok 0`, so `encode(&[])` is `""` and does not end with `"\r\n"` | "Note that the output always ends with the separator." |
| **R-DEC-ERR-ORDER** | `decode_mut(&BASE64, b"!===", buf3) = ok (Err {read 0, written 0, error {position 1, kind Padding}}, _)`; similarly `BASE32` on `b"A!A====="` gives `Padding` at 3 | Symbol: "The position is the first invalid character"; `DecodeError::position`: "represents the first encountered error". The model gives `Symbol` at 0 and 1. |
| **R-SPEC-EXTRA-PAD** (`alloc`) | `{symbols "0123456789abcdef", padding Some('=')}.encoding()` is `Err` | `padding` field docs list only "ASCII and must not be a symbol" |
| **R-SPEC-WRAP-LIMIT** (`alloc`) | a BASE64 spec with `wrap.width = 256` (a multiple of 4) or a 256-byte separator is rejected | `Wrap` docs list only the multiple-of rule |

## 6. Public API inventory (proposed classification; the proof agent finalizes)

| Item | Feature | Proposed contract |
| --- | --- | --- |
| `enum DecodeKind {Length, Symbol, Trailing, Padding}` (derives Debug, Copy, Clone, PartialEq, Eq) | core | data type, used by C-DEC-* |
| `impl Display for DecodeKind` | core | no functional contract (formatting) |
| `struct DecodeError {position, kind}` (derives) | core | data type; C-DEC-ERR-POS |
| `impl Display for DecodeError` | core | no functional contract (formatting) |
| `impl std::error::Error for DecodeError` | std | no functional contract (dyn Error) |
| `struct DecodePartial {read, written, error}` (derives) | core | data type; C-DEC-PARTIAL |
| `enum BitOrder` (derives) | alloc | data type; C-BITORDER-EX |
| `enum Character {Symbol{value}, Padding, Ignored, Invalid}` (derives) | core | data type; C-INTERPRET |
| `Character::is_symbol` / `is_padding` / `is_ignored` / `is_invalid` | core | C-CHAR-IS-SYMBOL / -PADDING / -IGNORED / -INVALID |
| `type InternalEncoding` (doc-hidden) | both | no contract (hidden representation) |
| `struct Encoding(pub InternalEncoding)` (doc-hidden field; derives Debug, Clone, PartialEq, Eq) | core | domain D-CONST/D-SPEC; derives have no contract |
| `struct Translate {from, to}`, `struct Wrap {width, separator}` (Debug, Clone) | alloc | data types for C-SPEC-* |
| `struct Specification {…}` (Debug, Clone) | alloc | data type |
| `impl Default for Specification` | alloc | C-SPEC-DEFAULT |
| `Encoding::encode_len` | core | C-ENC-LEN |
| `Encoding::encode_align` | core | C-ALIGN |
| `Encoding::encode_mut` | core | C-ENC-MUT, C-PANIC-ENC-MUT |
| `Encoding::encode_mut_str` | core | C-ENC-MUT-STR |
| `Encoding::encode_append` | alloc | C-ENC-APPEND |
| `Encoding::new_encoder` | alloc | C-ENCODER |
| `Encoding::encode_write` | core | C-ENC-WRITE (likely excluded) |
| `Encoding::encode_write_buffer` | core | C-ENC-WRITE-BUFFER (likely excluded) |
| `Encoding::encode_display` | core | C-DISPLAY (likely excluded) |
| `Encoding::encode` | alloc | C-ENCODE |
| `Encoding::decode_len` | core | C-DEC-LEN |
| `Encoding::decode_mut` | core | C-DEC-MUT-OK, C-DEC-MUT-ERR, C-DEC-ERR-POS, C-DEC-PARTIAL, C-DEC-MUT-IGNORE, C-PANIC-DEC-MUT |
| `Encoding::decode` | alloc | C-DECODE |
| `Encoding::bit_width` | core | C-BITWIDTH |
| `Encoding::interpret_byte` | core | C-INTERPRET |
| `Encoding::is_canonical` | core | C-CANONICAL-FLAG |
| `Encoding::specification` | alloc | C-SPEC-OF, C-SPEC-ROUNDTRIP |
| `Encoding::internal_new` (doc-hidden `const fn`) | core | no contract (hidden; see F-HIDDEN) |
| `Encoding::internal_implementation` (doc-hidden) | core | no contract (hidden) |
| `struct Encoder<'a>` (Debug) | alloc | C-ENCODER |
| `Encoder::append`, `Encoder::finalize`, `impl Drop for Encoder` | alloc | C-ENCODER |
| `struct Display<'a>` (Debug), `impl core::fmt::Display for Display<'_>` | core | C-DISPLAY (likely excluded) |
| `struct SpecificationError` (Debug, Copy, Clone) | alloc | data type for C-SPEC-ENCODING-ERR |
| `impl Display for SpecificationError` | alloc | no functional contract (formatting) |
| `impl std::error::Error for SpecificationError` (incl. `description`) | std | no functional contract (dyn Error) |
| `Specification::new` | alloc | C-SPEC-NEW |
| `Specification::encoding` | alloc | C-SPEC-ENCODING-OK, C-SPEC-ENCODING-ERR, R-SPEC-* |
| 18 constants `HEXLOWER` … `BASE64URL_NOPAD` | core | parameters in §4; C-CONST-PARAMS (generic proofs) or per-constant instances of every §5.1 contract; C-CONST-SPEC (alloc) |

## 7. Trust boundaries and non-claims

- **Model faithfulness.** The model is trusted to express RFC 4648 and the rustdoc. Its
  evidence is the §10 vectors and every rustdoc example, checked in the file. The
  `#guard` checks run in the interpreter and are not kernel proofs.
- **Aeneas/Lean.** The extraction, the Aeneas standard-library models (slices, `usize`
  arithmetic, `assert!`/`assert_eq!` as `fail`) and the Lean kernel are trusted.
  `unsafe` blocks (`from_raw_parts`, `from_raw_parts_mut`, `from_utf8_unchecked`,
  `as_mut_vec`) are not modelled by this specification. If the proof replaces them with a
  model or an adaptation, it must disclose that and keep release correspondence as a
  separate item. `safety_assert!` is `debug_assert!`, so release builds do not check it.
- **Not claimed:** behaviour above the documented `usize` limits; performance and
  vectorization; pointer identity in `encode_mut_str`; the uninitialized tail of
  `decode_mut`'s output ("should not be read"); the exact kind and position of errors for
  encodings with ignored characters beyond C-DEC-ERR-POS and C-DEC-PARTIAL; the chunked
  decoding protocol described under `decode_len` (only its per-call facts, via
  C-DEC-PARTIAL); RFC 2045, RFC 5155 and DNSCurve conformance beyond the documented
  parameters; any `Encoding` not in D-CONST/D-SPEC; formatting output; `Debug` output.
- **Native tests** (rustdoc tests, crate tests) are reported separately from formal proof
  and are not evidence for any contract above.

## 8. Candidate findings for the proof agent

These are hypotheses to check, not verdicts. Some of them come from reading the release
source while writing the inventory. The proof agent must confirm each one on extracted code
or with a native reproduction before any report uses it.

- **F-WRAP-EMPTY.** The `Specification` rustdoc says "Note that the output always ends with
  the separator." The documented length formula and the natural reading give an empty
  output for an empty input. For BASE64_MIME, `encode(b"")` is then `""`, which does not
  end with `"\r\n"`. This is a documentation imprecision (R-WRAP-EMPTY).
- **F-ERR-ORDER.** For padded encodings, a block that contains both a non-symbol before
  its padding run and a padding run of invalid length may report `Padding` at the first
  padding character instead of `Symbol` at the earlier invalid character. Example:
  BASE64 `"!==="` gives `Padding(1)`, not `Symbol(0)`. This would contradict "Symbol … The
  position is the first invalid character" and the "first encountered error" wording if
  "first" means least position (R-DEC-ERR-ORDER). If confirmed, C-DEC-MUT-ERR is refuted
  for padded encodings and C-DEC-ERR-POS remains the proved form.
- **F-EXTRA-PAD.** `Specification::encoding` appears to reject a padding character for
  bit widths 1, 2 and 4 (`SpecificationError` text "unnecessary padding"). The `padding`
  field docs state only "must be ASCII and must not be a symbol". The theory section says
  padding is *useful* for widths 3, 5 and 6, but not that other widths are rejected
  (R-SPEC-EXTRA-PAD).
- **F-WRAP-LIMIT.** `Specification::encoding` appears to reject a wrap width ≥ 256 or a
  separator of ≥ 256 bytes ("invalid wrap width or separator length"). The `Wrap` docs list
  only the multiple-of rule (R-SPEC-WRAP-LIMIT).
- **F-HIDDEN.** `Encoding`'s field and `Encoding::internal_new` are public in safe code but
  `#[doc(hidden)]`, and the internal invariants are stated only in a source comment. An
  `Encoding` built from arbitrary bytes might make `encode`, `encode_mut_str`,
  `encode_append` or `encode_write` produce a `str`/`String` that is not UTF-8. The UTF-8
  check is `safety_assert!` = `debug_assert!`, and the conversion is
  `from_utf8_unchecked`. Corrupt wrap or length bytes might also reach the unchecked slice
  helpers. These are hidden APIs, so this would be a robustness or soundness note, not a
  violation of documented API. It needs a native reproduction (Miri), not Lean.
- **F-DECODEPARTIAL-TYPE.** The `DecodePartial::written` doc compares
  `written <= decode_len(read)`, but `decode_len` returns a `Result`. The contract reads it
  as "`decode_len(read)` is `Ok m` and `written ≤ m`" (C-DEC-PARTIAL). If `read` can be an
  invalid length for some encoding, this reading fails.
- **F-RFC-CONCAT (boundary, not a defect).** The padded RFC encodings (BASE64, BASE64URL,
  BASE32, BASE32HEX) decode concatenations with interior padding, such as
  `"AA==AA==" → [0,0]`. RFC 4648 does not define decoding of interior `=`. Its §3.3 lets a
  referring specification ignore it. The crate documents this extension, so it does not
  contradict "conforms to RFC4648" for encoding or for single-padding inputs. Report it as
  a scope note only.
- **F-TRANSLATE-CHAIN (low).** The `translate` docs say the target "must have been
  assigned a semantics". It is unspecified whether a character assigned by an earlier
  translation entry counts. The model translates in one step, which is enough for the 18
  constants.
- **Terminology note (not a finding).** The `BitOrder` and `Specification` docs call the
  conversion "little-endian" even for MSB-first encodings. The model does not use that
  framing for `msb = true`. It is checked against the documented examples instead.

## 9. Non-binding proof-architecture notes

- Each constant is a static byte table. Generic theorems over `Valid e` with
  C-CONST-PARAMS instances avoid proving 18 copies. Per-constant evaluation is suitable for
  C-BITWIDTH, C-INTERPRET (256 cases), C-CANONICAL-FLAG and C-ALIGN.
- `dispatch!` expands into nested matches over `bit`, `msb`, `pad` and `wrap`, producing
  many monomorphic paths. The specification is the same on every path.
- Investigate early whether `encode_mut`/`decode_mut` extract at all. They are the core
  algorithms. They use raw-pointer chunking, closures in `vectorize` and generic `Static`
  parameters. Contracts on `encode_len`, `decode_len`, `bit_width`, `interpret_byte` and
  similar accessors do not establish the correctness of the encoding or decoding algorithm.
