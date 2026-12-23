# MIME 0.3.18 Creusot recording package

The package copies the verified Rust source, Cargo configuration and Why3 settings.
The package name changes from `mime-creusot` to `mime` in both Cargo files. The
release README is included. The [profile report](../results.md) describes the full
verification copy, excluded code and native comparisons.

## Local validation on 2026-12-23

A fresh copy outside the repository passed the selected Creusot command with the
prover cache disabled. Proof JSON and Why3 session XML matched the [inventory](../targets.json)
of 38 roots across 11 selected modules. The proof build also translates 68 unclaimed
modules. The 10 selected functions have byte-identical signatures and bodies in the
pinned release and the verification copy. This correspondence does not extend to the
entire crate. See the [source changes](../correspondence.md).

Local diagnostics used the scanner and importer from cargo-proofs 0.5.0 and 0.4.1.
Both matched 24 goals to four public methods. The mapping preserves the UTF-8 offset
and arithmetic premises of `Mime::subtype`, `suffix` and `essence_str`. The fourth
method, `AsRef<str> for Mime`, has no extra precondition. `Mime::type_` appears in
the scanner but Creusot emits a directory named `type`, which prevents the recorder
from matching the method. Its proof, the name accessors, iterator constructor,
private helpers and trait refinement are supporting evidence. The diagnostics do
not create records. Check the actual record before publication.

## Reproduction

From `mime/0.3.18/creusot`, run these checks without recording.

```sh
python3.11 publication/check.py --release
bash publication/record.sh --print
```

The release check uses the version's locked release copy or the restored source.
To check existing sessions from a freshly verified package, additionally pass
`--sessions /path/to/staged/package` to the Python checker. The checker compares
the input files, compiled inventory, proof trees and XML to the profile. The profile
runner separately validates the toolchain and reconstructs root names.

An authorized recording needs a clean commit reachable on the configured GitHub
remote. Use the directory containing cargo-proofs 0.5.0 as `PROOFS_BIN_DIR`.
The wrapper loads only the Creusot environment. The recorder fetches the remote
and verifies a detached checkout. Its local state depends on the manifest path.

```sh
PROOFS_BIN_DIR=/path/to/recorder/bin bash publication/record.sh
```
