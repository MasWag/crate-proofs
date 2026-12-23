# Record the registered Aeneas report

The [recording package](aeneas/crate/) contains the Hamming Rust subject
derived from the locked release and the three maintained Lean models and
proofs. The generated modules use ordinary paths in the recording package.
The sole catalogue claim maps the adapted `generic_hamming` to its Lean
theorem. The build also checks the two supplementary scalar-kernel theorems.

Use the [previous recorder preparation](../../publication/README.md) with
[the additional exact-profile patch](recorder-registered.patch). It extends
the existing checked dependency-cache and three-theorem build checks to the
registered Aeneas revision. The Lean backend remains the official pinned Git
dependency, and the CLI independently performs the mapped theorem audit.

Run from a clean pushed checkout with no competing ancestor Cargo configuration.
From `aeneas/crate/proofs`, use Rust 1.94.1 for API discovery and the Lean
toolchain in `lean-toolchain`.

```bash
RUSTUP_TOOLCHAIN=1.94.1 cargo proofs run --manifest-path ../Cargo.toml -- lake build
```

The local [managed results](../aeneas/profiles/default/results.md) record
fresh extraction and comparison evidence and native tests. The recorder builds
the committed Lean model and checks the theorem against the selected claim.
