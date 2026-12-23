# Name and text verification boundaries

The Creusot profile checks the generic default name lookup and the adapted
text parsers against the [independent specification](specification.md#text-boundary).
Name lookup checks the empty query first, then returns the raw bits of the
earliest whole-name match in declaration order. The generated inherent
lookup has separate behavior for an [empty renamed flag](../verification/findings/BITFLAGS-002.md).

## Parser correspondence

[The adapted parser](src/parser.rs) shares a loop across strict and unsigned
modes. It follows the release's initial trim, raw bar split, per-token trim,
empty-token check, hexadecimal-prefix branch and whole-name lookup. The
loop calls the modeled split's next operation directly. Matches express
the release's `Option` combinators and early `Result` propagation. The flag
dictionary dispatches insertion through the checked `Flags` method.

The strict prefix decoder rejects a lowercase hexadecimal prefix with
`InvalidHexFlag`. The unsigned decoder strips the same prefix and uses
the release's u32 hexadecimal conversion. The checked unsigned
`ParseHex` adapter maps a conversion error to the release error kind. A
separate bitwise proof checks the mask intersection in the truncating
wrapper after its underlying parse succeeds. Truncation forwards parse
errors unchanged. The profile proves the following results under the lawful
`Flags` contracts.

| Release entry | Observed result |
| --- | --- |
| `from_str_strict` | Whole-string parse of names. The earliest malformed token gives its exact error kind. A successful parse gives the union of the names' raw bit sets. |
| `from_str` | Whole-string parse of names and u32 radix-16 tokens. It retains all bits of successful numeric tokens and reports the earliest error kind. |
| `from_str_truncate` | Same unsigned parse errors. Success intersects the parsed word with all declared bits. |

An all-whitespace input yields the empty word before splitting. Empty
segments after a separator remain tokens and fail at their position.
The verified loop tracks the original token sequence, the unprocessed
suffix, and the successful mask sequence. The contract observes bit sets and
no-std error kinds. Owned error strings, `Display` output and unrestricted
trait overrides are outside this correspondence. The
[native comparison](tests/parser_release.rs) exercises finite inputs and
observes raw words and error variants.

## Standard-library models

The existing Creusot scalar view treats a string as a Unicode scalar
sequence. Local external contracts and direct standard-library adapters
provide these observations and termination.

| Call | Contract observation |
| --- | --- |
| `str::is_empty` | The scalar sequence length is zero. |
| str's PartialEq::eq | Both complete scalar sequences are equal. The release reference equality forwards to this implementation. |
| `str::trim` | Remove exactly the maximal surrounding Unicode White_Space, with an empty result when every scalar is whitespace. |
| `str::split` and `Split::next` for the literal bar | A nonempty sequence of bar-free segments, including leading and trailing empties, whose single-bar intercalation equals the input. Each next yields the first remaining segment or reports exhaustion. |
| `str::starts_with("0x")` | The first two scalars are lowercase 0 and x. |
| `str::strip_prefix("0x")` | On the same condition, return the suffix after these two scalars. |
| `u32::from_str_radix` with base 16 | Accept one optional leading plus followed by at least one ASCII hexadecimal digit. The exact Horner value fits u32. Otherwise fail. Leading zero digits may extend the input past eight digits. |

The wrappers contain only these concrete standard-library calls. Their
contracts are reviewed assumptions about the pinned standard library.
The Creusot prover checks the bitflags parser, its error conversions, the
decoder dispatch refinements and the sequence lemmas using those
assumptions. The reviewed core sources are relative to
`rustc --print sysroot`, under `lib/rustlib/src/rust/library/core/src`
in `nightly-2026-08-03` on `aarch64-apple-darwin`.

| Core source | SHA-256 |
| --- | --- |
| str/mod.rs | d666d132ec12f943d3aa4d5e2572238780f8d9335ea89d2f9ccc211b3ea410da |
| str/traits.rs | c62e78cdf36bca4eddef7653d564b693044e1bab1a81301acddbd6354c10ca16 |
| str/iter.rs | cdef6b6f95e5af6051387612c754d4a1d3f18661b16865751355dcdee7792149 |
| str/pattern.rs | 878333fb2b4371194f0853b93ff4fc53efe02be878f603b546ab5ae00fa3eefd |
| char/methods.rs | 72fd2f3410301437e51eee5395f8dfd625296de6a63529af78c6960d3c96d4dd |
| unicode/unicode_data.rs | d3d218b7574f08efe423e9d4b6b539e700046aca4f2a2793d38164ec5a1b00b2 |
| num/mod.rs | 8cac84ac990b23623b3f737455ce638960b3c649d815edc832cb4f6c4a3c1cca |

Core string emptiness compares byte length with zero and string equality
compares UTF-8 bytes. Their scalar models use the nonempty UTF-8 encoding of
each scalar and uniqueness of UTF-8. The trim implementation calls
`trim_matches` with `char::is_whitespace`. The unsigned radix implementation
reads ASCII bytes, evaluates radix-16 digits, and checks the magnitude
on the path where overflow is possible.

## Annotation-only probes

[The release probes](probes/text-release.py) restore the context of
the pinned release by copying the checksum-validated source into fresh
neutral Cargo directories. Each probe adds termination and trivial
diagnostic postconditions without changing the executable bodies. Run
the script with the pinned launcher and data directory from the
[profile setup](README.md). It records compiler diagnostics and the
exact staged source hashes under `.work/text-probes`.

The pinned annotations expose calls without termination contracts for
the original name operations, string split and trim, prefix operations,
primitive radix parsing, `Try` branches and `FromResidual` conversions.
The untouched crate also emits verification obligations for `Iterator`
implementations without `IteratorSpec`. These observations motivated
the explicit checked loop and narrow standard-library models.

The `to_writer`, `to_writer_strict`, `to_writer_truncate` and primitive
`WriteHex` probes additionally reach `fmt::Write::write_str`,
`fmt::Write::write_fmt`, `fmt::Arguments::new`, and
`fmt::rt::Argument::new_lower_hex` without usable termination
contracts. The generic callback can terminate early with an error, and
arbitrary writer implementations need behavior and termination premises for
a rendered-output contract. This profile leaves writer bodies,
formatting internals and roundtrips open. The
[signed residual witness](../verification/findings/BITFLAGS-001.md)
demonstrates a formatter-to-parser roundtrip failure at `i8::MIN`.
