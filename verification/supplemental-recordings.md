# Supplemental Aeneas recording packages

## Published on 2026-12-25

Eight standalone packages added 25 public claims. Commit `db553870` contains
the local proof work. The [recorded source](https://github.com/MasWag/crate-proofs/tree/8a1b94782cf4f0fd3a2439cc8ec072f4ad8817e3)
contains the publication packages. The [inventory](publications.json) lists
each report's run ID and revision.

| Report | Version | Profile and configuration | Mapped behavior | Claims |
|---|---|---|---|---:|
| [#108](https://proofs.rs/report/108) | bit-vec 0.10.2 | [counts](../bit-vec/0.10.2/publication/recordings/counts/proofs.toml) | Logical one and zero counts, checked overflow, block traversal and size hints | 4 |
| [#113](https://proofs.rs/report/113) | bit-vec 0.10.2 | [predicates](../bit-vec/0.10.2/publication/recordings/predicates/proofs.toml) | Any, none and all, including the empty vector | 3 |
| [#110](https://proofs.rs/report/110) | bit-vec 0.10.2 | [access](../bit-vec/0.10.2/publication/recordings/access/proofs.toml) | Set, push, callback construction and an unchecked read under an explicit slice law | 4 |
| [#111](https://proofs.rs/report/111) | bit-vec 0.10.2 | [range](../bit-vec/0.10.2/publication/recordings/range/proofs.toml) | Borrowed iterator cloning, skipping and exact length hints | 3 |
| [#112](https://proofs.rs/report/112) | bit-set 0.11.1 | [counts](../bit-set/0.11.1/publication/recordings/counts/proofs.toml) | Count, deprecated length and emptiness for u32 blocks | 3 |
| [#114](https://proofs.rs/report/114) | bit-set 0.11.1 | [subset](../bit-set/0.11.1/publication/recordings/subset/proofs.toml) | Inclusion in both directions for u32 blocks | 2 |
| [#109](https://proofs.rs/report/109) | anstyle-parse 1.0.1 | [release](../anstyle-parse/1.0.1/publication/recordings/release/proofs.toml) | State changes, both enum conversions and parameter iterator initialization | 4 |
| [#115](https://proofs.rs/report/115) | toml_writer 1.2.0+spec-1.1.0 | [stream](../toml_writer/1.2.0+spec-1.1.0/publication/aeneas/crate/recordings/stream/proofs.toml) | Key and string builder metrics with adapted callees | 2 |

The two borrowed `IntoIterator` implementations are supporting results.
The recorder does not discover those references as separate public APIs.
The owning `BitVec` implementation is a different callable. Additional
bit-set word sizes, the parser UTF-8 helper and the modeled TOML writer
loop also stay outside the mappings. The access package combines each
mutation's success and panic contracts in [Mutation.lean](../bit-vec/0.10.2/publication/recordings/access/proofs/Mutation.lean).
The unchecked read assumes `InBoundsRead`. Its separate index bounds proof
uses no slice read assumption.

## What was checked

Each package preserves the import closure of the supplement's audited
Lean modules. Separate Lake projects keep incompatible generated modules
with the same name apart. The adjacent `evidence.json` identifies the
original replay, SHA-256 digests of its selected files, additional packaging
inputs, feature selection and ordered mappings. The access project includes
the formatting equivalence check. The TOML project uses the same pinned
Aeneas revision with the canonical repository URL used by the dependency
cache. Its Cargo files and source tree matched the derived extraction copy.

All eight projects built on macOS arm64 with Lean 4.35.0 using a prepared
Lake dependency cache. Each source selection matched its replay. For all
25 mapped names the local checker confirmed theorem declarations with
only the allowed transitive axioms `propext`, `Classical.choice` and
`Quot.sound`. This audit does not validate the Rust translation or
discharge the library assumptions listed in each report.

The patched 0.5.0 recorder rebuilt each selection from the pushed source.
All eight runs passed. The server validated every API binding in dry runs
before publication. The published reports matched the submitted API identifiers, theorem references, preconditions, source links and report
fields after trimming final newlines. Native checks are documented in
the corresponding version's `aeneas/PROFILE/README.md`.

## Local verification

Start at the repository root with Python 3.11 or newer. Select a directory
containing one of the configurations above. The following example builds
a temporary copy to keep the recording source clean.

```sh
profile=bit-vec/0.10.2/publication/recordings/access
build=$(mktemp -d)
cp -R "$profile/proofs" "$build/"
(cd "$build/proofs" && lake build)
python3.12 verification/check-recording.py "$profile" --build "$build/proofs"
```

Without `--build` this checks only the package inventory, pins and mapping
metadata. To compare a fresh extraction as well, run the version-local
`bash aeneas/PROFILE/verify.sh` after the managed setup, then pass the
printed run directory to `--replay`. For toml_writer pass its `proofs`
subdirectory. A clean checkout contains all selected Lean inputs and
does not need the original ignored runs for a standalone build.

## Recording after a push

Prepare the [0.5.0 recorder](aeneas-recorder.md) with the repository patch.
Use a clean checkout at the pushed commit. The following example assumes
the repository root and the profile variable above. The manifest path
is relative to the Lean directory. The configuration path is relative to
the Cargo package directory.

```sh
name=$(basename "$profile")
set --
case "$profile" in
  bit-set/*) set -- --no-default-features ;;
esac
(cd "$profile/proofs" && cargo +1.94.1 proofs run --manifest-path ../../../Cargo.toml \
  --proofs-config "recordings/$name/proofs.toml" "$@" -- lake build)
```

Keep the same package path, feature flags and configuration for subsequent
validation. Check the recorded source commit, APIs, preconditions and
feature list before submitting any report.
