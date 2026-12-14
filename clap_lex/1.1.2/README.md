# clap_lex 1.1.2 verification

The [crates.io index](https://index.crates.io/cl/ap/clap_lex) listed 1.1.2 as the newest non-yanked release on 2026-12-14. [source.lock.json](source.lock.json) records the complete release inventory and archive digest. The package metadata identifies [db86ef6e](https://github.com/clap-rs/clap/tree/db86ef6eccb2ed5ae16d3035982907692ecb10ef/clap_lex). The outer Cargo workspace targets the restored files under `.work/source`.

Astra wrote the [observable contracts](SPEC.md). Sol implemented the extractions, adaptations and Lean proofs. The primary reviewer inspected the contracts and generated models, probed release methods independently and reproduced the findings against the unchanged archive.

## What the results cover

- The [default profile](aeneas/profiles/default/results.md) checks the actual cursor constructor, seek operation, RawArgs cloning and derived ArgCursor clone and comparison operations. Seek assumes 64-bit usize and includes signed reinterpretation, saturation and clamping. [API mappings](aeneas/profiles/default/proofs.toml) are restricted to the release bodies.
- Separate [cursor fragments](aeneas/profiles/default/proofs/FragmentProofs.lean) expose lookup and advancement before conversion to a borrowed OS string, and use a byte slice for the argument round trip.
- The [byte profile](aeneas/profiles/bytes/results.md) targets classification, short and long option decomposition and the number heuristic. The [verification patch](aeneas/profiles/bytes/patches/byte-lexing.patch) makes encoded bytes explicit. Check the profile inventory for the exact set of audited contracts. No adapted operation is mapped to a release method. The differential tests provide finite evidence for correspondence. Formal equivalence to the original OS-string wrappers remains open.
- [Extraction diagnostics](verification/BOUNDARIES.md) cover the other release methods. The proofs rely on Rust compilation, Charon and Aeneas translation, Aeneas library semantics and the Lean kernel. They leave platform conversion, unchecked slice reconstruction, allocation, arbitrary iterators and process arguments outside the established guarantees.

## Findings

[CLAP-LEX-001](verification/findings/CLAP-LEX-001.md) demonstrates panics in remaining and insert after a read at the end. [CLAP-LEX-002](verification/findings/CLAP-LEX-002.md) records that the numeric heuristic accepts a bare dash and an exhausted short-flag iterator. See the [native reproduction evidence](verification/findings/README.md) for the observed behavior and controls.

## Reproduction

Use an aarch64-apple-darwin host and the [managed setup prerequisites](../../verification/aeneas-management.md). The [tool lock](aeneas/profiles/default/toolchain.lock.json) pins unmodified Aeneas and Charon, Lean 4.35.0, extraction Rust nightly-2026-09-17 and native Rust 1.94.1. The repository's cargo-proofs preparation patch is separate. Run these commands in this directory, in order.

```sh
export CARGO_HOME="$PWD/.work/cargo-home"
bash scripts/setup.sh --profile default
manifest="$PWD/Cargo.toml"
(cd "${TMPDIR:-/tmp}" && cargo +1.94.1 fetch --locked --manifest-path "$manifest")
bash scripts/verify.sh --profile default
bash scripts/setup.sh --profile bytes
bash scripts/verify.sh --profile bytes
bash verification/findings/run.sh
bash verification/native_review.sh
bash verification/probe.sh
```

The managed runs regenerate the models, compare them with the maintained files, rebuild Lean and audit the named theorems. Logs are local under `.work/runs`. The last three commands reproduce native findings, check 65,545 inputs (all two-byte strings and nine additional cases) for search, splitting and applicable short-flag operations, and inspect extraction failures, respectively. None of these three commands proves a theorem.
