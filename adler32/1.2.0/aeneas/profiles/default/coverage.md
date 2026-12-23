# Formal coverage for adler32 1.2.0

The selected Aeneas model regenerates byte-for-byte from the unchanged release
with both default features and `--no-default-features` on aarch64-apple-darwin.
The single named profile audits the shared model. The theorem inventory maps
ten public callables.

| Release API | Checked behavior |
| --- | --- |
| `RollingAdler32::new` and `Default::default` | Exact initial state (1, 0). |
| `RollingAdler32::from_value` and `hash` | Unpack every u32 into 16-bit limbs and repack every such state. |
| `RollingAdler32::update` | Successful scalar Adler recurrence for every 16-bit limb pair and u8. |
| `RollingAdler32::update_buffer` | Successful independent list fold, across one-byte, short iterator, full 5,552-byte block, 16-byte tail group and final scalar tail branches. Includes empty input and arbitrary raw checksum seeds. |
| `RollingAdler32::from_buffer` | The same fold from the initial state. |
| `RollingAdler32::remove` | Exact successful release arithmetic at every usize age and u8 for 16-bit limb pairs. Additional checked rolling law through 65,521 bytes and specific counterexample at 66,033 bytes. |
| `Clone::clone` and `clone_from` | Copy all source state fields. The inherited operation uses the pinned standard-library model on the regenerated concrete Clone dictionary. |
| `adler32<R: Read>` | Outside the audited model. Native tests cover actual reader behavior. |

The buffer contracts require enough modeled usize headroom for checking the
next 5,552-byte block. The checked `sliceHeadroom_of_rust_length` implication
covers every valid Rust byte slice with length at most isize::MAX. The modeling
type admits additional slices through usize::MAX. The state bound covers every
32-bit `from_value` seed, including halves above the Adler modulus.

The core proofs interpret the unchanged Rust algorithm through Aeneas's
scalar, iterator, slice and loop models. The [reader extraction probes](../../../verification/reader-boundary.md) emitted
`core.io.error.Error` and `alloc.io.read.Read.read.default` as axioms. Requesting
their bodies moved the first translation failure to
`core/src/io/borrowed_buf.rs:66:33`, where Aeneas rejected a raw mutable reference
with slice metadata. No partial reader output was admitted into the proof.
The input registry release and tool revisions are pinned. Other targets,
wasm, and the sysroot-internal `rustc-dep-of-std` feature are outside scope.

The independent specification and the implementation differ at large rolling
window ages because wraparound in u32 introduces a residue of 225 modulo
65,521. The bounded rolling theorem and the counterexample are supplementary
to the theorem of exact release behavior.
