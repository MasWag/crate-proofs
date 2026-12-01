# IO and formatting methods: retained verification boundaries

Reproduced 2026-11-11 using unmodified pinned Aeneas and Charon. Classification:
unsupported dependency/model boundaries, with secondary internal translation
errors; no crate behavior defect established. Both APIs remain unverified. No
axiom-based or formatter-stub theorem is accepted.

Specification: [default specification](../aeneas/profiles/default/specification.md).
Source/tool identities: [source lock](../source.lock.json) and
[toolchain lock](../aeneas/profiles/default/toolchain.lock.json). These probes use
the explicit adapted compute source in `.work/adapted`; the selected public
`adler32` and derived `Debug` bodies remain unchanged from release. This is
source-reviewed correspondence, not a formally checked release equivalence.

Aeneas: `be86ab0f1989d04944292b345b24c435be3ad10a`; Charon:
`08d7c9d50144bd84848212c24701253585e90d1f`; extraction Rust:
`nightly-2026-09-17`, target/host `aarch64-apple-darwin`, default `std` feature.
The original inputs and backend source snapshots are archived below.

## Generic `adler32<R: BufRead>`

The actual generic loop translates with explicit `fill_buf` and `consume` calls
and returned reader state. Initial extraction fails the repository's axiom check
because the generated `core.io.error.Error` is an axiom type. Explicit dependency
selection exposes the following chain:

1. Include `core::io::error::Error`: generated structure contains opaque `Repr`.
2. Include `core::io::error::repr::Repr`: bitpacked representation contains opaque
   `NonNull` and `CustomOwner`; translation also reports `Unexpected inputs:
   ty1: !; ty2: !` in `core/src/result.rs:2188:4-2188:52` and emits partial output.
3. Include `core::ptr::non_null::NonNull` and `core::io::error::CustomOwner`:
   Aeneas fails type analysis at `core/src/ptr/non_null.rs:79:0-79:35`:

   ```text
   unsupported type: (Generated_Types.TPattern (
      (Generated_Types.TRawPtr ((Generated_Types.TVar (Generated_Types.Free 0)),
         Generated_Types.RShared)), Generated_Types.NotNull))
   ```

The [minimal reproducer](probes/io-formatting/nonnull.rs) is an identity function
on `NonNull<()>`; it independently reproduces this same type-analysis diagnostic,
without checksum code, reader methods, or `?` control flow. Charon succeeds;
Aeneas exits 1 for the minimizer and 2 for the full dependency probe. Further
body inclusion cannot eliminate this unsupported representation. Refactoring the
application loop cannot remove the public `io::Result` error type. A separate
generic-error kernel could support a conditional theorem, but would leave the
release IO adapter correspondence unproved. Finite reader assumptions must also
account for destructor semantics before implying real Rust total termination.

## Derived `Debug::fmt`

Exact selection: `{impl core::fmt::Debug for crate::Adler32}::fmt`. The actual
body extracts and calls `debug_struct_field2_finish` with `Adler32`, `a`, `b`,
and the two raw halves. This is extraction success, not an output guarantee.

Pinned `Aeneas/Std/Core/Fmt.lean:15` declares `Formatter` as an axiom type. Its
`debug_struct_field2_finish` definition at lines 132–140 ignores names and values,
returning `.ok (.Ok (), fmt)`. It represents neither emitted text, formatting
flags, nor failing writer traces. No useful output/error guarantee follows.

Selecting the dependency with the exact supported Charon pattern
`core::fmt::_::debug_struct_field2_finish` makes its LLBC body transparent.
Aeneas nevertheless resolves its registered builtin model and keeps that stub
call in generated Lean. The CLI exposes no model-override option. Rewriting the
derive using ordinary formatter builders still encounters the same model;
proving a separate string renderer would not establish actual formatter behavior.

## Reproduction and evidence

From repository root, after the version's pinned setup and adapted input restore:

```bash
export PATH="$PWD/adler/1.0.2/.work/selected-tools/aeneas/bin:$PWD/adler/1.0.2/.work/selected-tools/aeneas/charon/bin:$PATH"
export AENEAS_EXTRACT_RUST=nightly-2026-09-17
export CARGO_TARGET_DIR="$PWD/adler/1.0.2/.work/io-probe-build"
python3.11 scripts/aeneas-extract.py adler/1.0.2/verification/harness \
  --config adler/1.0.2/verification/probes/io-formatting/bufread-owner.json \
  --output adler/1.0.2/.work/io-owner-fresh
python3.11 scripts/aeneas-extract.py adler/1.0.2/verification/probes/io-formatting \
  --config adler/1.0.2/verification/probes/io-formatting/nonnull.json \
  --output adler/1.0.2/.work/nonnull-fresh
```

Output directories must be new. Original full cwd/argv and source/tool digests
are retained in the archive; Debug's exact direct command is in
`payload/debug-actual/commands.json`. The inherited unused Creusot patch warning
is retained; no Creusot activation was used. Initial minimizer attempts failed
at Cargo lock generation; `minimal-output3` is the successful Charon reproduction
that reaches the stated Aeneas failure.

[Local archive descriptor](probes/io-formatting/archive.json), SHA-256
`11ead02042ecc108c7fdadbecb64e6cd439bbed3a63aa11479cce0c92a9b05b5`,
store `.work/evidence-archives`. Availability is **local-only** with no public
retrieval URL. Exact members: `payload/bufread-owner/aeneas.log`,
`payload/minimal-output3/aeneas.log`, `payload/debug-actual/adler.llbc`,
`payload/debug-actual/Adler.lean`, `payload/input-snapshots/Fmt.lean`, and
`payload/inventory.json`. The archive helper verified the complete archive.
Packaging supplies provenance and no proof result. No upstream report, verifier
modification, generated-model edit, or publication occurred.

## Inherited integer defaults

The pinned Rust hash trait supplies12 stable integer defaults. `write_u8` is now proved by extracting its actual generic default body separately and specializing it to the exact generated required-method dictionary. This avoids emitting a concrete trait instance with unsupported optional fields; the connection to actual generated `write`/`finish` is proved, with no correctness premise.

The remaining11 stable defaults have concrete frozen-toolchain boundaries. `verification/probes/integers_actual.json` selects additive calls to all actual defaults. Charon succeeds; Aeneas rejects `to_ne_bytes` scalar-to-array `transmute` for u16/u32/u64/u128/usize (5 scalar widths). Pinned backend source has fixed-width to_le_bytes/to_be_bytes models but no to_ne_bytes model; pointer widths are not in those fixed-width models. The signed methods cast and delegate to the corresponding unsigned default. The generated generic signed body/instance additionally requires fields absent from the backend's builtin Hasher record. Selecting only u8/i8 avoids the transmute errors but still emits invalid concrete-instance Lean: `Hasher.write_u8`/`write_i8` fields do not exist. This exact invalid-field compilation is retained in the diagnostic archive.

Reproduce from repository root after setup, with the version's selected tools on PATH and `AENEAS_EXTRACT_RUST=nightly-2026-09-17`:

```sh
python3.11 scripts/aeneas-extract.py adler/1.0.2/verification/extensions --config adler/1.0.2/verification/probes/integers_actual.json --output adler/1.0.2/.work/fresh-wide-boundary
python3.11 scripts/aeneas-extract.py adler/1.0.2/verification/extensions --config adler/1.0.2/verification/probes/expanded-success.json --output adler/1.0.2/.work/fresh-concrete-byte
```

First command must fail at Aeneas; second may generate output but compiling it under the selected proof environment must fail with missing Hasher fields. Partial or invalid output is never maintained as a proof model. `verification/probes/integer-boundaries.archive.json` identifies the complete local-only original diagnostics: `payload/wide/aeneas.log`, `payload/concrete-byte/lean.log`, both generated/LLBC files and `payload/commands.json`. The archive is in `.work/evidence-archives` and has no public URL.

Full Charon monomorphization was also probed as a selection workaround, but frozen Aeneas rejects concrete array/slice type representations in preprocessing and the one-byte array body. No Aeneas patch or external-default rewrite is used to claim inherited-method verification. The unstable `hasher_prefixfree_extras` defaults `write_length_prefix`/`write_str` are unavailable in the selected stable native configuration; direct probes remain unattempted, rather than being reported as experimentally unsupported.
