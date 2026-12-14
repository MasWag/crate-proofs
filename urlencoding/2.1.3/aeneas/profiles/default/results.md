# urlencoding 2.1.3 verification results

Offline run `default-_6cbz6a1` on 2026-12-14 passed on aarch64-apple-darwin.
Aeneas and Charon are unmodified. The [tool lock](toolchain.lock.json)
records Lean 4.35.0 and a preparation patch for the proofs-rs CLI.
The runner checked all three generated Lean files byte for byte, rebuilt the
local package and audited [24 named theorems](theorems.json). Transitive
dependencies are limited to propext, Classical.choice and Quot.sound.
Input fingerprints agreed before and after. See the [audit summary](evidence/summary.json)
and [local archive descriptor](evidence/archive.json).

Astra specified the byte operations and proved the model laws. Sol implemented
the Rust adaptations and Lean proofs. The primary agent checked the mapping,
source correspondence, independent native comparisons and combined audit.

## Public contracts and core proofs

- [decode_binary](proofs/Proofs/Decode.lean) succeeds for every modeled byte
  slice, including malformed escapes and non-UTF-8 input. It returns the
  borrowed input exactly when there is no percent sign. Otherwise it returns
  an owned vector with the specified decoded bytes, even if no escape was
  valid. The output length never exceeds the amount consumed. The generated
  Cow variants are checked. The model does not identify memory addresses.
- [Encoded::new and Encoded::str](proofs/Proofs/Encode.lean) retain their
  inputs. These are the other two public contracts. Their bodies match the release.
- The extracted encode_bytes loop produces the exact uppercase percent
  encoding and the correct borrow flag when the encoded length fits in usize.
  Every output byte is ASCII. If borrowing is selected, the original bytes
  are identical and ASCII. The nibble helper contract requires a value below 16.
- [Round trip](proofs/Proofs/RoundTrip.lean) composes the extracted encoder
  loop and extracted decode_binary. Under the same size condition, decoding
  the produced vector as a slice returns the input bytes in either Cow variant.
  This strengthens the independent [model law](proofs/Specs/Codec.lean).
- [Streaming step](proofs/Proofs/Stream.lean) establishes the maximal safe
  prefix, the percent triplet at the first unsafe byte, agreement with the
  canonical encoding and strict progress when there is a byte to escape.
  The release shift and mask agree with division and remainder by 16.

## Correspondence and limitations

The [adaptation](../../../verification/adaptation/src) keeps the public signatures.
The release decoder splits around percent signs. The indexed version scans
for a percent sign and reprocesses the input from the start on the owned path.
For a valid first digit and invalid second digit the release copies two bytes.
The adapted loop copies the percent sign and retries. Codec.decode_bad_second
proves the corresponding model equality. The loop invariant bounds each
output prefix by consumed input. The original NeverRealloc guards and allocator
capacity are outside the proof. The encoder fills a vector one byte at a time
instead of using the release's batched callback and optional skipped write.
These changes have no general machine-checked equivalence proof.

The [release probe](../../../scripts/probe.sh) encounters opaque iterator
operations in encoding and an unsupported raw slice operation during decoding.
The [adapted probe](../../../scripts/probe-adapted.sh) still encounters opaque
String and UTF-8 conversions. [Including standard-library code](../../../scripts/probe-includes.sh)
exposes unsupported transmute operations between str and byte slices.
Consequently encode_binary, encode, decode, Encoded::to_str and to_string
are not verified end to end. The actual unchecked string conversions,
UTF-8 error values, allocation success, complete callback loop, Encoded::write,
append_to, Display formatting and I/O failure effects remain outside scope.
The streaming step proof alone does not establish these effects.

## Native checks and findings

Rust 1.94.1 passed nine unit tests and four doctests on each source.
[Native comparisons](../../../verification/native/comparisons.rs) checked
150,950 inputs at each of opt-level 0 and 3 against both implementations and
an independent Rust oracle. Cases include every byte pair, every two-byte
suffix after a percent sign, overlapping escapes, non-UTF-8 and long runs.
Selected writer tests injected short writes and failures at each output offset.
No content discrepancy was observed. These finite checks are separate from Lean.

[URL-001](../../../verification/findings/URL-001.md) records the release's
temporary allocation on borrowed encoding. The allocator probe only links
the original library for the measured operations.
