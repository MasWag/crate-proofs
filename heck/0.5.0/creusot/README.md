# heck 0.5.0 with Creusot

This independent workspace investigates the conversion functions that could not
be translated by the adjacent Aeneas profile. It uses the unmodified Creusot
0.14.0 release, its matching model packages and Rust nightly-2026-08-03.

The subject is an explicit adaptation of the locked heck release. The eight
owned `str` conversions call a scalar pipeline in both native and proof builds.
Its contracts describe the entire returned string, including separators,
one-to-many case mappings, lower camel case's first word, and positional final
sigma. Termination is a separate checked obligation with narrowly identified
standard-library assumptions. Read the [specification](specification.md),
[assumptions](assumptions.md), and [source correspondence](correspondence.md)
before interpreting the [current results](results.md).

The original eight `Display` implementations and formatter helpers remain in
the native build and are excluded from the proof build. Successful proofs of
the owned adaptation do not prove these bodies or all-input equivalence with
the release. The original findings are retained as a
[documentation mismatch](../verification/findings/HECK-001.md) and a
[Unicode behavior boundary](../verification/findings/HECK-002.md).

## Reproduction

Set `CREUSOT_DATA_HOME` to the isolated, matching Creusot 0.14.0 installation
and put its launcher and the pinned Why3 tools on `PATH`. The tool lock and
runner identify the actual compiler, model libraries and prover binaries.
Do not activate the adjacent Aeneas toolchain or the repository's older
Creusot bootstrap as a substitute. From the repository root:

```sh
python3.11 heck/0.5.0/creusot/scripts/verify.py
```

The source preparation script checks the release inventory before and after
applying [source.patch](source.patch) to a fresh neutral workspace. Running
Cargo from a neutral directory avoids the repository's ancestor Cargo patch;
the independent manifest alone does not provide that isolation. Native tests
and the finite comparison corpus are separate from formal proof. A successful
historical result applies to its recorded input hashes, not subsequent edits.
