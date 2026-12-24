# Recording selected Aeneas proofs

Use a clean checkout of the pushed commit. The recorder is built separately
from the pinned translation tools. Start at the root of a disposable
proofs-rs checkout at 9272bb9c36c57f9f0dea6ccb95c435092a84bbcb.

```sh
git apply "$CRATE_PROOFS/verification/aeneas-recorder-0.5.0.patch"
cargo +1.94.1 build --locked --manifest-path cli/Cargo.toml
export PATH="$PWD/cli/target/debug:$PATH"
```

The patch selects the exact package version for Cargo dependency trees.
It lets the recorder discover generic methods in expanded Rust
and pass the requested Cargo feature selection to expansion. For a
single-member Aeneas workspace it passes local feature names directly to
`cargo metadata`. For example, `phf_shared` uses `--features ptrhash`.
Confirm that the recorded features include `default`, `std` and `ptrhash`.
Cargo treats `phf_shared/ptrhash` as a dependency feature in that workspace.

On Unix,
AENEAS_PUBLICATION_PACKAGE_CACHE can point to a trusted Lake packages
directory containing the locked dependencies, including their build products.
The recorder checks the Git URLs, revisions and tracked files before linking
dependencies into a clean build. These checks do not authenticate ignored
build products. Leave the variable unset to build without this cache.

From the version directory, check the source tree and theorem mapping first.
Use the feature flags specified by the package when recording.

```sh
if test -f publication/check.py; then
    python3.12 publication/check.py
else
    python3.12 ../../verification/check-aeneas-publication.py .
fi
cd publication/proofs
cargo +1.94.1 proofs run --manifest-path ../Cargo.toml -- lake build
```

For packages with disabled default features, add `--no-default-features`
before `--`. For an explicitly enabled feature use `--features NAME`
for both recording and publication. Check the resulting SARIF against the report configuration.
Only mapped release theorems contribute claims. Building supplementary
Lean modules does not establish equivalence to the original Rust.
