# STRSIM-001 — Sørensen–Dice undercounts similarity for UTF-8 text

## Identity and classification

- Crate/version: `strsim/0.11.1`
- Component: release implementation, `strsim::sorensen_dice`
- Kind: implementation bug
- Confidence: reproduced at pinned inputs
- Resolution: open in the tested release
- First observed and last reproduced: 2026-12-01
- Upstream report: [rapidfuzz/strsim-rs#79](https://github.com/rapidfuzz/strsim-rs/issues/79), open in the public snapshot inspected.
- Upstream fix: issue #79 discusses [PR #64](https://github.com/rapidfuzz/strsim-rs/pull/64) as a draft carrying the character-count change. The PR revision and its behavior were not independently checked.

## Pinned inputs

[source.lock.json](../../source.lock.json) has SHA-256
`43972d2814146dabbd4a77861f26eb5fa5eb7b26db1f313bc09aeed224940583`.
The exact crates.io archive has SHA-256
`7da8b5736845d9f2fcb837ea5d9e2628564b3b043a70948a3f0b778838c5fb4f`
and identifies release Git revision `76c5a900e6e12cfc605eee5ab6e36300384c8682`.
The affected code is in `src/lib.rs` lines 704–751. The profiles, Rust compiler
and target are specified in the [native evidence index](README.md). No
optional features are involved.

## Expected and observed behavior

`"éa"` has one character bigram `éa` and `"éab"` has two, `éa` and `ab`.
Their intersection contains one bigram. The documented Sørensen–Dice
coefficient on these bigrams gives `2 × 1 / (1 + 2) = 2/3`.

`sorensen_dice("éa", "éab")` returns `0.4`. After filtering whitespace,
the function creates character bigrams but normalizes by the two UTF-8 byte
lengths minus two. The byte lengths are three and four, so the implemented
fraction is `2 × 1 / (3 + 4 − 2)`. The ASCII and whitespace enumeration
in the [native evidence index](README.md) serves as a control.

## Reproduction and evidence

Run `bash verification/findings/reproduce.sh` from `strsim/0.11.1`.
The [minimal reproducer](sorensen_dice_unicode.rs) has SHA-256
`236e62ce1d67f6ff3c97a64e153248d54423429e20d0216a51a1fb4ff4089da0`.
The comparison exits 101 in both profiles. Original local logs under
`.work/native-findings.My4TFs` are listed below.

| Member | SHA-256 |
| --- | --- |
| `debug/sorensen_dice_unicode.log` | `1da8c6c566ab3ad0fe14aecc397c98b28e8f02660e43f4764d3b6256bf7ec70d` |
| `release/sorensen_dice_unicode.log` | `2fbdeb322b673ba89c99de001e476138df8a4b1bfaceeb47df238f2f7e63e7ee` |

The release cannot satisfy the character-bigram coefficient for all UTF-8
inputs. Counting the lengths in Unicode scalar values after filtering, or
counting total bigrams directly, would use the same unit as the numerator.

## Standalone finding

### Sørensen–Dice undercounts similarity for UTF-8 text

`sorensen_dice` in strsim 0.11.1 counts shared character bigrams, then
normalizes with UTF-8 byte lengths. When the inputs remain unequal after
whitespace removal, share a bigram, and contain a multibyte character,
extra bytes lower the score.

```rust
fn main() {
    assert_eq!(strsim::sorensen_dice("éa", "éab"), 2.0 / 3.0);
}
```

The inputs share the bigram `éa` and have one and two bigrams respectively,
so the expected score is two-thirds. The function returns `0.4`.
[Upstream issue #79](https://github.com/rapidfuzz/strsim-rs/issues/79)
