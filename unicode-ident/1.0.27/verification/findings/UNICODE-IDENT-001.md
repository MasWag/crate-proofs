# Supplementary Unicode characters lose high bits on 16-bit targets

## Identity and classification

| Field | Value |
| --- | --- |
| ID | UNICODE-IDENT-001 |
| Crate and component | unicode-ident 1.0.27 release implementation |
| Kind | Implementation bug in property classification |
| Confidence | Reproduced at pinned inputs by MSP430 compilation and inspection of constant return values |
| Resolution | Open |
| First observed and last reproduced | 2026-11-30 |
| Upstream status | No exact match in the searches performed. No issue filed as part of this investigation. |
| Upstream fix | Unchecked |

## Pinned inputs

The [release source lock](../../source.lock.json) had SHA-256
`41de98aea266db3978985fd51b86d0be361a0431f40a40e946b0ce3f54e7ff12`.
The registry archive SHA-256 was
`a2c754d6c33795a1c324727428e5a7dedb5b06195f9890bdbcba760d3e246563`
and its source revision was `c1ac3afb721f3cea6527bc2255340a04d0de3ca0`.
The evidence uses `src/lib.rs` and `src/tables.rs` from that archive. Both
checksums are enforced by the reproduction script.

The target was `msp430-none-elf` with `target_pointer_width="16"`. The cross-build
used Rust `nightly-2026-09-17` at
`923c95cdf5ba65cea505aa2ea829f578e1506ed8` on `aarch64-apple-darwin`
with optimization level 3, no crate features, and default release settings
for overflow checks. Homebrew LLVM 23.1.6 linked and optimized the target LLVM
IR and emitted assembly. The tool binary SHA-256 values were:

| Tool | SHA-256 |
| --- | --- |
| `llvm-link` | `7319705f413e6cc594cae136536ee15c2d59bae4a9ff26eaf911a44308c3e802` |
| `opt` | `669ecfddfd78a4d3c07ee987af66a109d48dc860df7a5bb3fe53b149c155980f` |
| `llc` | `d862e8cae064aef3f005be086b1e16ba72b0f7f38e37917527363082ceabc2fe` |

## Expected and observed behavior

The APIs document that they return whether a character has the corresponding
XID property. The Unicode 18.0.0 data list U+10000 LINEAR B SYLLABLE B008 A
in the interval U+10000–U+1000B for both properties, so both functions should
return `true`. [Unicode 18.0.0 data](https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt)

The target probe calls both public APIs and encodes `is_xid_start` in bit 0 and
`is_xid_continue` in bit 1. With the unchanged release tables linked, the
optimized `msp430-none-elf` function for U+10000 emits `ret i8 0`
(`clr r12; ret` in assembly), so both results are `false`. The same target and
build returned mask 3 for the BMP control U+00AA, as the data specify. The
[64-bit release execution](../native-results.md) matched Unicode 18.0.0 on both
inputs and every other scalar. The MSP430 evidence comes from target code
generation. No device or emulator execution was performed.

## Reproduction

The [Rust probe](../msp430_xid.rs) has SHA-256
`40441cf3e524dd422a15275d60c3b2a9d0e47a765ab3f88ed4053144a1b3488f`. It uses the
two release APIs through a separate `no_std` crate.

From the version directory, restore the locked release to `.work/source`.
Use Rust `nightly-2026-09-17` with the `rust-src` component and LLVM 23.1.6.
Set `LLVM_BIN` if that LLVM installation is outside the script's Homebrew default.

```sh
./scripts/check-msp430.sh
```

The [command](../../scripts/check-msp430.sh), SHA-256
`51276577177a4b9bf14e561b02e037e7f1935bf83e1c4500d3ab018f05892f33`,
exited with status 0 after checking masks 0 and 3 for the two inputs. Local
evidence is available in the ignored `.work` directory.

| Local artifact | SHA-256 |
| --- | --- |
| `.work/msp430-check.log` | `74ad518c99e5667354055864a01d75ca080b0f994d16726c7b024b5b6a6a32d0` |
| `.work/msp430-xid/evaluated.ll` | `7bd0ef9e6e02167f77e8d01acf2f37c34be5a46d357f623e9522df13957fea75` |
| `.work/msp430-xid/evaluated.s` | `f67abb502561608622d3c34e3e34636576ccfc0ef8570e43cbec5f036e2242cf` |

## Cause, impact and proof scope

Each classifier tests ASCII on the original `char`. Its non-ASCII branch
converts that same scalar to `usize` before computing the trie index and leaf
byte. At 16 bits, U+10000 becomes zero. The original character still enters the
non-ASCII branch. It selects trie entry zero and reads bit zero at leaf offset
96 for `XID_Start` and 3,168 for `XID_Continue`. Both offsets are in bounds and
both bits are clear. The demonstrated impact is incorrect classification. The
64-bit run and any proof restricted to a 64-bit pointer width cover a
different target configuration.

## Resolution and regression

Keep the scalar arithmetic in `u32` through division for the trie index and
reduction for the leaf byte. The resulting indices fit in 16 bits and can be
converted to `usize` for array access. That change was not applied or evaluated
in this investigation. U+10000 is the regression input.

Read-only GitHub searches for `16-bit`, `msp430`, `avr`, and `truncation`
returned no matching upstream issues. Checks for issue templates and contributing
instructions at the usual paths on the upstream default branch returned 404.
[Upstream repository](https://github.com/dtolnay/unicode-ident)

## Issue draft

**Supplementary XID membership is wrong on 16-bit targets**

### Description

On `msp430-none-elf`, unicode-ident 1.0.27 returns `false` from both XID
classifiers for U+10000. The non-ASCII lookup converts the code point to
16-bit `usize` before computing the trie index, dropping the high bits.

### Steps to reproduce

With unicode-ident 1.0.27, call the classifiers on a 16-bit target.

```rust
use unicode_ident::{is_xid_continue, is_xid_start};

let ch = '\u{10000}';
let membership = (is_xid_start(ch), is_xid_continue(ch));
assert_eq!(membership, (true, true));
```

### Expected behavior

Unicode 18.0.0 lists U+10000 in both XID properties.
[Unicode 18.0.0 data](https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt)

### Actual behavior

Optimized MSP430 code generated for these API calls returns `(false, false)`.
The result was checked in target code generation without running it on a device.

### Environment

unicode-ident 1.0.27 with Rust `nightly-2026-09-17` targeting `msp430-none-elf`.
