# HECK-001 — Word boundaries depend on preceding case and can precede a terminal uppercase letter

## Identity and classification

- Crate/version and component — heck 0.5.0 release implementation and documentation
- Kind and confidence — documentation mismatch, reproduced at pinned inputs
- Resolution — open, observed and reproduced 2026-11-29
- Upstream — [#18](https://github.com/withoutboats/heck/issues/18) and [#58](https://github.com/withoutboats/heck/issues/58) are open discussions about number boundaries. They describe other inputs. A fix revision was not checked.

## Pinned inputs and reproduction

The [source lock](../../source.lock.json) has SHA-256
`ed55b7fb867f6c2c991b2ff95393230d9616cf8d044d9e4c2d2d9cd69d01a2cf`.
The unchanged release archive has SHA-256
`2304e00983f87ffb38b55b444b5e3b60a884b5d30c0fca7d82fe33449bbe55ea`.
The native run used Rust 1.100.0 (`0ef1bc386059596dada8fb65b50425aab2ea637a`),
host and target `aarch64-apple-darwin`, no features, and default unoptimized
`rustc` settings. The [reproducer](word_boundaries.rs) has SHA-256
`dba5f7899bbaf8abb9ef74d32f5e7c1aaa74544a7f34a5a9308ff6b100608fbf`.

From `heck/0.5.0`, put the checksum-matching archive at
`/tmp/heck-0.5.0.crate` and run the following with the matching Rust toolchain.
Exit status 0 confirms the recorded release behavior.

```sh
mkdir -p .work/native-repros
tar xf /tmp/heck-0.5.0.crate -C .work/native-repros
rustc +stable --edition=2021 --crate-name heck --crate-type rlib .work/native-repros/heck-0.5.0/src/lib.rs --out-dir .work/native-repros
rustc +stable --edition=2021 --extern heck=.work/native-repros/libheck.rlib verification/findings/word_boundaries.rs -o .work/native-repros/word_boundaries
.work/native-repros/word_boundaries
```

## Expected and observed behavior

The [word-boundary documentation](https://docs.rs/heck/0.5.0/heck/#definition-of-a-word-boundary)
says to split before an uppercase character followed by lowercase letters.
Read literally, this gives `1|Ab` and therefore `"1_ab"` in snake case.
The release returns `"1ab"`. It returns `"a_b"` for `"aB"`, a boundary
case the documented rules omit. Controls `"a1Ab"`, `"A1Ab"`, and
`"1_Ab"` return `"a1_ab"`, `"a1_ab"`, and `"1_ab"`, respectively.

The shared segmenter retains the previous cased scalar within each current
word. Digits can carry an existing lowercase or uppercase mode through to
the next letter. A digit prefix alone leaves the mode unset. The lower-to-upper
rule also applies when the uppercase letter is terminal. Release tests such as
`abcDEF` and `99BOTTLES` establish that both behaviors are part of the
existing implementation. The examples above are native observations, and
the shared segmenter's impact on the other conversion APIs follows from
source inspection. A documentation clarification can preserve the existing
behavior. The reproducer was run once against the freshly unpacked archive.
