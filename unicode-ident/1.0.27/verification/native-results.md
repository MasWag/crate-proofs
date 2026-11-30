# Native release checks

Both public classifiers from the unchanged unicode-ident 1.0.27 release agreed
with Unicode 18.0.0 across all 1,112,064 Rust scalar values on
`aarch64-apple-darwin`. The standalone Rust comparator parsed the
`XID_Start` and `XID_Continue` entries directly from
`DerivedCoreProperties.txt`. It called the original public APIs and checked
the release tables independently of the Lean specification generator. [Unicode 18.0.0 data](https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt)

| API | Members | Mismatches | Largest unchecked leaf offset | First scalar attaining it |
| --- | ---: | ---: | ---: | --- |
| `is_xid_start` | 158,716 | 0 | 5,215 | U+3FDF8 |
| `is_xid_continue` | 162,081 | 0 | 8,063 | U+1E9F8 |

Before each non-ASCII release call, the harness calculated the release offset
with checked multiplication and addition and checked it against the shared
8,064-byte leaf table. It checked the fallback trie entry and zero leaf chunk
for each API. It also checked U+007F and U+0080 at the ASCII branch boundary.
These are finite execution results on a 64-bit host. The separate
[16-bit target finding](findings/UNICODE-IDENT-001.md) documents a different
result on MSP430.

Run from the version directory with the release files restored to `.work/source`
and the exact UCD file available at the default path or supplied as an argument.

```sh
./scripts/check-native.sh
```

The script compiled the two release source files with Rust 1.94.1
(`e408947bfd200af42db322daf0fadfe7e26d3bd1`) using optimization level 3,
overflow checks, and debug assertions. It checked both source digests against
the registry release and verified the UCD file digest
`09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9`.
The run on 2026-11-30 exited with status 0. The local output in
`.work/native-check.log` has SHA-256
`aaa25f88425b83cb6e14b8144f4be65117ac3bf821808b994cc91588c17f1318`.
[Release source lock](../source.lock.json) · [Rust harness](native_xid.rs)

## Published comparison-test dependency mismatch

The archive's `tests/compare.rs` was also run with the normalized manifest and
locked registry dependencies:

```sh
CARGO_HOME="$PWD/.work/cargo-home" cargo +1.94.1 test --locked --offline --test compare
```

It exited 101 at U+0558: unicode-ident 1.0.27 returned `true`, while the
registry `unicode-xid` 0.2.6 dependency returned `false`. That dependency's
tables declare Unicode 16.0.0. The archive's `Cargo.toml.orig` specifies a
workspace patch to a `unicode18.0.0` Git branch of `dtolnay-contrib/unicode-xid`;
the normalized published manifest does not include this patch. Thus this
comparison mixes Unicode versions. It is a test-configuration limitation,
not evidence that the release classifier disagrees with Unicode 18.0.0.

The local `.work/release-compare.log` has SHA-256
`e2221db22c664f45b66247e3929b84eacab3ae1aa79202f5a9048ad70cff3452`.
The invocation also recorded the repository's unused inherited Creusot path
patch; no Creusot dependency was selected. This failed test is not counted as
a passing upstream suite. The independent official-data census above avoids
the mismatched comparison dependency.
