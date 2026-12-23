# Extraction source and correspondence

The native workspace builds the crates.io release of utf8_iter 1.1.0 from
[the source lock](../../source.lock.json) and records its dependency graph in
[Cargo.lock](../../Cargo.lock). The crate archive advertises upstream revision
`17ac91ec5c6e18cf31a38dc1c0a704aebd35bb1f`. The
[registry index records](../registry-releases.json) identify both published
archives. The [dependency source lock](utf_types.source.lock.json) checksums the
utf_types 1.0.0 archive and inventories every file.

The extraction workspace under `.work/adapted` is derived independently.
[derive.py](../../scripts/derive.py) checks release bytes and dependency bytes
before applying the transformations below. The managed run checks the complete
derived file inventory before extraction and again after the Lean audit.

| Transformation | Correspondence to release behavior |
| --- | --- |
| [Slice splitting and option branches](handler-slices.patch) | An empty slice returns `None`. On nonempty slices, splitting returns a reference to the byte at index 0 or length minus 1 and the corresponding tail or prefix slice. The early-return branches preserve propagation of `None`. The Lean slice lemmas check the returned value and remaining bytes against both list shapes. |
| [Constructor parameter names](constructor-names.patch) | Renaming the local handler parameters prevents the generated Lean identifier from shadowing the module name. Rust function signatures, arguments and stored values correspond directly. |
| [Size hint rounding](size-hint.patch) | Dividing the byte length by four and adding one when the remainder is nonzero computes `div_ceil(4)`. The quotient and optional increment fit in `usize`. The resulting Lean checks establish the exact hint and its lower and upper bounds on the partition count. |
| [Dependency byte-enum constructors](../../scripts/derive.py) | The generated match arms use every release discriminant of the seven byte enums. On a valid discriminant the selected enum variant equals the release `repr(u8)` transmute result. The explicit invalid arm panics. The original unchecked constructor requires a valid discriminant, and the Lean contracts check the range and exact byte result for the five byte enum types used by the decoder. |

The decoder's original branch order, digit masks, and lookup table remain part
of the extracted program. The dependency constructors are resolved to actual
extracted bodies. The source argument and native comparisons support
correspondence. The audited theorems prove the derived bodies and their relation
to the mathematical partition. Equivalence of complete Rust release and derived
programs is outside the proofs.

## Retained extraction probes

The [probe manifest](probes.json) identifies the pinned host, tools, diagnostics
and hashes. The [archive descriptor](probe-archive.json) identifies the
local-only raw files in `.work/evidence-archives`. The final extraction commands
and byte comparison are in the accepted verification run.

| Target | Observed boundary |
| --- | --- |
| Release generic byte steps with default dependency selection | Charon emitted both selected bodies. Aeneas raised an exception while inspecting the fields of the opaque dependency type `ThreeByteSequence`. |
| Release generic byte steps with `utf_types` bodies selected | Aeneas rejected the casts from `u8` to byte enums. The partial Lean also had unresolved slice split and option branching operations. |
| Concrete character-producing byte wrappers with standard character bodies selected | Aeneas rejected the `u32` to `char` transmute and the non-ASCII replacement-character constant. |
| Valid-string handler iterators and minimum lead search | The generated Lean contained opaque declarations for slice iterator access, unchecked option branches, and UTF-8 string operations. |
| Generic indexed `count` | Initial generation left the inherited count implementation opaque. Expanding the iterator bodies encountered mixed mutually recursive trait, type and function declarations and an unsupported pattern type. |
| Standard-library `usize::div_ceil` in size hints | The selected body emitted unresolved Lean constants for division and remainder. The retained arithmetic rewrite uses supported scalar operations. |

The maintained command is `bash scripts/verify.sh --offline` from the version
directory after setup. To probe a different root, use the same pinned tool store
and Charon Cargo invocation shown by `extraction.json`, changing only the root
selectors or dependency includes documented in [the probe manifest](probes.json).
Early scratch runs used the inherited unused Cargo patch marker. The maintained
runner isolates Cargo in a neutral working directory and preserves the release
lockfile.
