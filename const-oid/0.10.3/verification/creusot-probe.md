# Creusot front-end probe for const-oid 0.10.3

On 2026-12-13 the macOS arm64 probe used Creusot 0.14.0 with
nightly-2026-08-03 in a temporary directory outside the repository. This
isolated the Cargo patch for another Creusot version. There were no optional
features. The [Aeneas results](../aeneas/profiles/default/results.md)
and the separate [Creusot specification](../creusot/specification.md)
describe the two verification targets.

The unmodified package lacks the required dependency on `creusot-std`.
To probe the release bodies, unpack the [pinned source](../source.lock.json)
into an isolated directory. Seed Cargo.lock from the Creusot workspace, add
`[dependencies.creusot-std]` with `version = "=0.14.0"` to Cargo.toml and
append `extern crate creusot_std;` to src/lib.rs. Allow Cargo to resolve
the combined lockfile once, then run `cargo creusot --only coma -- --lib --locked`.
A recursive diff against the pinned src directory confirmed that only the
extern declaration and a blank line were added.

Translation stopped with 20 diagnostics before solving any verification
conditions. The public MAX_SIZE constant references the less visible
DEFAULT_MAX_SIZE. Arcs lacks IteratorSpec. Comparison implementations require
DeepModel for RootArcs, Buffer, Error, ObjectIdentifier and ObjectIdentifierRef.
Deref also needs a ghost check. These diagnostics concern the Rust-to-Coma
interface and missing contracts. They establish neither a runtime failure
nor that each individual function is beyond Creusot.

The Aeneas [scope record](../aeneas/profiles/default/specification.md)
describes a different failure in the dotted parser. Slice patterns hit
PtrMetadata and an indexed rewrite still required an axiom for str::as_bytes.
Other omitted functions include outstanding proof work. The
[release findings](findings/) constrain which properties can hold even in an
ideal translation. In particular, requiring every accepted value to use the
shortest encoding or every successful owned conversion to preserve its full
input length would contradict observed release behavior.
