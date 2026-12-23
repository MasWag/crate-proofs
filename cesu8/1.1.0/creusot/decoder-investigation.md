# Decoder proof investigation

The initial decoder proof covered both public functions on ordinary UTF-8 inputs. The modeled presence of a scalar sequence whose UTF-8 bytes equal the input establishes that `std::str::from_utf8` cannot return an error. On success its modeled string bytes equal the entire input, and the release wrapper returns that string as `Cow::Borrowed`. The model observes byte values and the Cow discriminant. The full arbitrary-input acceptance and output contract is specified in [specification.md](specification.md).

## Initial surrogate conversion trial

The selected helper contracts give exact arithmetic for a complete surrogate pair. They assume the second byte is A0 through AF, the fifth byte is B0 through BF, and the third and sixth bytes are each 80 through BF. Under these premises the helpers compute the two 10-bit payloads, add them to U+10000 at their respective weights, and return the four base-64 digits of the resulting scalar with ordinary UTF-8 tags.

The initial verification workspace adapted the helper bodies. Subtracting 128 replaces masking away the continuation tag on the required byte ranges. Multiplication by 1024 and addition replace the disjoint shift and OR of the two 10-bit payloads. Division and remainder replace the four masked shifts. The scalar bounds assertion remains in the body. The initial selected proof applied to that arithmetic implementation. The follow-up checked the original bitwise calculations using separately proved bitwise lemmas.

A separate trial attached the same contracts to the original helper bodies. With Creusot 0.15.0-dev on macOS arm64 and the configured Z3 and Alt-Ergo portfolio, compilation succeeded and Why3find exited 1. The `dec_surrogate` goal had one of two leaves proved, and the `dec_surrogates` goal had ten of thirteen leaves proved. The open original-body goals establish a proof limitation in this run. There was no native mismatch identified by that diagnostic.

## Initial whole-input fallback trial

A compilation trial removed the ordinary-UTF-8 precondition and required `ordinary_utf8(bytes@) == borrowed_bytes(result, bytes@)`. The resulting wrapper still needs to check the fallback branch, while this milestone contract gives no acceptance or output-content guarantee for canonical CESU-8 that fails ordinary UTF-8 validation. Creusot generated Coma for the widened wrapper and the iterator parser. The solver invocation was interrupted before a proof verdict.

The generated wrapper calls the parser without a postcondition connecting its success flag to final output bytes. On that branch the debug assertion requires the transformed vector to pass validation, and `String::from_utf8_unchecked` requires a scalar sequence whose UTF-8 bytes equal the vector. The arithmetic helper postcondition alone supplies four numeric bytes. For parser composition the iterator remainder must be related to the source byte sequence, and copied or transformed tokens must be related to the accumulated vector through the writes. The success invariant must also supply validity of the entire final byte sequence. A complete rejection proof must rule out a canonical parse of the whole input, including a valid prefix followed by malformed data. These application obligations remained open in that trial. The standard-library validation model supplies the ordinary UTF-8 decision and matching bytes on its own successful calls.

## Local diagnostic artifacts

The temporary source snapshots and generated Coma are retained locally under `../.work/creusot-decoder-trials/` relative to this workspace. The `release-bitops/` directory includes the two Why3find JSON proof trees and an exit-summary transcript. The `unrestricted-fastpath/` directory includes the widened source, compilation log and the generated wrapper and parser Coma. The trial command was `cargo creusot --only coma -- --locked --offline`. The bitwise proof used `why3find prove --no-cache --no-autodetect --no-autoload -j 1 --summary` on the two generated helper files with the installed Creusot Why3 configuration. These diagnostics are independent of the selected proof run and support no additional public API claims.

The pinned release is identified by [source.lock.json](../source.lock.json), whose
SHA-256 is `7e1b52c5e1219750c782ec552b87c6e6e2872fd5a42cde7c73ec7a0506125254`.
The local `SHA256SUMS` in the trial directory binds both source snapshots, the
generated Coma and the available proof and compilation results. Its SHA-256 is
`ef977b032acde7944c487ea953c68714954f9eeb28122a461980a9f9f07f143b`.

## Follow-up implementation

The follow-up keeps the release's whole-input UTF-8 check, fallback iterator
reads, malformed-token branches, vector output, debug validation and unchecked
string construction. It extracts the per-token body from the loop and wraps the
existing iterator reads and cloned-vector extension in helpers with byte-level
postconditions. The continuation helper retains the release mask test and
establishes its equivalence to the numeric continuation range for every byte.
The `slice::Iter::next` bridge observes the leading byte and the remaining
suffix, including preservation of the empty iterator on exhaustion.

The token contract gives the number of bytes consumed and the decoded scalar on
success. It connects the existing emitted bytes to that scalar's ordinary UTF-8
encoding. The loop relates the original fallback parse to the already-emitted
scalar prefix and the parse of the remaining iterator. The parser's success
establishes exhaustion and exactly the initial vector bytes followed by the
ordinary UTF-8 encoding of the full parsed scalar sequence. The wrapper uses
this witness for the debug validation and unchecked constructor. The public
contracts distinguish a borrowed ordinary UTF-8 result from an owned result
whose scalar sequence re-encodes to the entire input in the requested variant.
They require rejection if neither encoding witness exists.

The checked iterator and buffer mechanics use the installed Creusot models.
The ghost scalar constructor binds to the installed Why3 `Char.of_int`, whose
inverse property is conditioned on a valid Unicode scalar. A separate checked
lemma exposes that property under the scalar-range premise. The wrapper uses
the installed presumed injectivity of the `Seq<char>::to_bytes` model to
recover the exact scalar view of the constructed string. The canonical CESU-8
relation is established separately through the token and whole-input lemmas.

The bounded diagnostic `trial-r8w0qho4` closed the token parser, the iterator
loop, the wrapper and both public function bodies, among its nine target files.
This trial used a stable copied proof workspace while maintained inputs were
still changing. Use the final integrated run for validation of the maintained
source and the separately checked canonical grammar lemmas.
