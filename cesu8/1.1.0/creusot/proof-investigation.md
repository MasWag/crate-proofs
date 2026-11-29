# Creusot proof investigation

## Expanded functional proofs

The expanded source proof run accepted the full functional contracts for the
two compatibility predicates and four public conversions. It also checked the
original bitwise surrogate helpers, the generated variant equality refinement,
the exact canonical fallback relation, and both proof-only consumers that call
the actual public encoder and decoder. The consumers check scalar equality and
the appropriate Cow variant. The [manifest](evidence/run-momljkjl/manifest.json)
contains the root inventory and its matching JSON and XML proof trees. This run
followed the scoped milestone recorded below.

The decoder parser still uses the release's iterator and vector writes. The
verification copy extracts one token as a private helper and adds proof-only
state for the relationship between remaining input and decoded output. The
proof of a successful whole fallback establishes the modeled precondition of
its unchecked UTF-8 string construction. The checked surrogate lemmas retain
the release's bit operations and establish the independent base-64 arithmetic
contract by checked bitwise proof cuts.

The encoder uses the same indexed traversal idea and follows the compatible
borrowed branch of each public conversion. Its private owned loop uses a
checked UTF-8 suffix split. It computes the supplementary scalar from
ordinary UTF-8 payload bytes because the original `str::Chars::next` call
requires an unavailable `IteratorSpec`. The adapted loop writes the same
canonical byte sequence and dispatches ordinary ASCII to `Vec::push` and
other copied chunks to `Vec::extend`. The capacity expression is `n / 2`.
A checked arithmetic lemma relates it to the release's `(n + n) >> 2` for
lengths through `isize::MAX`.

The [expanded source diff](evidence/release-to-expanded-creusot.diff) matches
both the maintained sources and the actual frozen proof workspace after
verifying the release archive and restored files against the source lock.
The [separate native log](evidence/native-expanded.log) records ten passing
tests and stable inputs. Formal source equivalence and allocation observations
are outside these claims.

### Formatting and error-text probe

A literal string in the exact `Error::description` postcondition failed to
translate with `Unsupported literal`. A scalar-sequence formulation
translated, but its goal applies the opaque `view_str` to a concrete Why3
string literal with no fact associating that literal with its scalar
sequence. The original `Display` body generates an impossible obligation at
the formatting machinery. The generated `Debug` body calls a modeled
`Formatter::write_str` with no observation of the emitted format text.
[Compiler diagnostics and Coma excerpts](evidence/diagnostics/error-observers)

## Initial restricted-domain investigation

The selected run used the installed Creusot 0.15.0-dev compiler with
`nightly-2026-08-03` on arm64 macOS. The fresh workspace inherited the
repository Cargo patch. Locked metadata selected the local Creusot
standard-library package at commit `1457ef3b0a378c30b8a878a7afb87fe637448957`.
The actual compiler, model, library, driver, and prover fingerprints are in
the [manifest](evidence/run-iho882c4/manifest.json).

Run `bash scripts/verify.sh` from this workspace. The installed Cargo
launcher passes a Why3find option that this installation rejects. The proof
script invokes Why3find directly, using the launcher configuration and
the supported `--no-autodetect` option. The local Why3 proof server needs a
working Unix socket. The runner compiles in a fresh copy, disables proof-cache
reuse, reconstructs the root names with Why3, and checks the proof tree in
both Why3find JSON and Why3 XML before accepting a selected target. Its
manifest distinguishes selected product and helper obligations, the scalar
bridge, exploratory diagnostics, and excluded trait methods.

### Source adaptations

| Function or definition | Change in the verification workspace |
| --- | --- |
| `UTF8_CHAR_WIDTH` | Uses a constant with the same 256 entries. The initial compiler rejected the release static. |
| Compatibility scanners | Use an indexed byte slice. Testing lead widths above three already skips the continuation bytes because their table width is zero. The Java scanner checks for byte zero before the width scan, preserving the order of its two decisions. |
| `to_cesu8_internal` | Reconstructs a supplementary scalar by extracting and combining the payload from four ordinary UTF-8 bytes. Translation of `str::Chars::next` required a missing `IteratorSpec` implementation. |
| `dec_surrogate`, `dec_surrogates` | Replace bitwise assembly with subtraction, multiplication, division and remainder. The helper contracts check the arithmetic version on the valid continuation-byte ranges. |
| `Variant` | Adds the proof tool's deep model derive to enable translation of the equality implementation. |

Release source and the actual fresh workspace produce the same checked
[unified diff](evidence/release-to-creusot.diff) as release source and the
maintained Creusot workspace. The release archive and source are checked
against the version source lock. The [native run](evidence/native-current.log)
includes differential checks and an independent Unicode scalar oracle.
Formal equivalence to the release remains open.

### Owned encoder

The selected public encoder contracts have an input compatibility premise.
They cover complete contents and the borrowed variant on that domain.
The owned branch needs an exact relation between the accepted input scalar
prefix and the accumulated CESU-8 vector. The scalar compatibility proof
does not track an encoding cursor or a transformed prefix.

The diagnostic pass kept the whole `vc_to_cesu8_internal` root open.
It also kept `vc_enc_surrogate` open. Inspection of the generated latter
goal shows that it requires the release assertion
`0xD800 <= surrogate && surrogate <= 0xDFFF` for an unconstrained `u16`.
The helper needs a surrogate-range premise, an exact three-byte result
contract, and callers that establish the premise. The encoding loop also
needs a checked UTF-8 boundary invariant to identify the width of the next
scalar, justify reads and arithmetic, and connect each branch's vector writes
to the ordinary and Java encoding models. The diagnostic prover budget gives
no failed-branch identification for the unsplit encoder body root.

### Decoder fallback and generated traits

`vc_decode_from_iter` remains open. The fallback parser and the construction
of a valid owned string require the whole-input obligations in the
[decoder investigation](decoder-investigation.md). The demonstrated
borrowed guarantee requires whole-input ordinary UTF-8, including raw NUL
or supplementary scalars where appropriate. There is no general
acceptance, rejection, or output-content theorem for fallback input.

The diagnostic concrete equality body for `Variant` has closed roots.
Its generated PartialEq refinement remains open and prevents an end-to-end
claim for bodies that need that trait dispatch. The selected compatibility
and borrowed conversion proofs do not reach this dispatch. Formatting,
error traits and the error type's generated Clone are outside the selected
scope. All generated Coma files are listed in the manifest.
