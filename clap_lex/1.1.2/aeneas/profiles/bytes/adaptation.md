# Encoded-byte lexing

The managed byte profile replays [the adaptation patch](patches/byte-lexing.patch)
against the locked clap_lex 1.1.2 release. The preparer verifies the adapted
Rust file hashes and the runner compares the generated Lean files byte for
byte. The independent contracts are in the [crate specification](../../../SPEC.md).
The verification uses the same Aeneas and Charon revisions as the default profile.

| Release operation | Proof input | Correspondence |
| --- | --- | --- |
| `ParsedArg::{is_empty,is_stdio,is_escape,is_short,is_long}` | Encoded-byte slice and ASCII length and prefix predicates | The wrapper provides `as_encoded_bytes()`. |
| `ParsedArg::to_short` | Prefix classification and remainder bytes | Removing the ASCII hyphen preserves the input bytes. Construction of `ShortFlags` remains an OS-string operation. |
| `ParsedArg::to_long` | First ASCII `=` in the nonempty suffix after `--` | The release searches candidate positions in ascending order. The adapted scan specializes this to one byte and preserves the slices on either side of the first match. The wrapper performs the original UTF-8 test on the name. |
| Private `is_number` | Numeric recognition on a byte slice | The body retains the release's enumerated loop and final exponent-position test. It accepts a slice directly in place of taking bytes from a string. |
| `ParsedArg::is_negative_number` | ASCII hyphen and number recognition on the suffix | The checker accepts only ASCII bytes. On success the original input is valid UTF-8, so the release UTF-8 check would succeed. |
| `ShortFlags::is_negative_number` | Private numeric checker on the unconsumed UTF-8 prefix | The wrapper retains its invalid-suffix guard. UTF-8 iterator state remains outside this model. |

In the release, transparent extraction of the string-to-byte conversion in
`is_number` fails on the reference transmute inside `str::as_bytes`. The
selected `to_long` path encountered opaque `OsStr` operations and a missing
`Iterator::find` model. See the [release extraction diagnostics](../../../verification/BOUNDARIES.md).

The Lean contracts quantify over all representable byte slices, including
non-UTF-8 sequences. They cover the adapted byte bodies. The original wrapper
correspondence arguments above are source review. The profile has no public
API recorder mappings. OS-string encoding semantics, the wrapper's unchecked
reconstruction and the UTF-8 validity test are outside these core theorems.
The cuts occur immediately before or after the nonempty ASCII hyphen prefix
or separator in bytes from the original OS string, as required by the Rust
conversion contract.

The native comparison builds the locked release and the patch-derived source
in both debug and optimized configurations. It compares the predicates, long
names and values, short iterator outputs and numeric observations on all byte
strings through length five over a twelve-byte alphabet and eight additional
cases. This gives 271,461 inputs per configuration, including invalid UTF-8,
embedded NUL, non-ASCII text and multiple separators. It is finite evidence
for the correspondence on the pinned Unix target.
