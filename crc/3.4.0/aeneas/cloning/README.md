# CRC clone and clone_from supplement

[Contracts](specification.md) · [Replay](replay.py) · [Theorem generator](generate.py)

The two managed profiles cover 111 of 171 built-in callable instances.
This separate experiment checks the 60 remaining method and type combinations.
The 30 Digest results require a static CRC reference. The 30 Crc results
use an explicit array-cloning model. These narrower results do not increase
the managed count or the published claim count.

[Run cloning-_jmz6eot](summary.json) passed all [60 named theorem
checks](mappings.json), with only the three permitted standard Lean axioms.
The separate native suite passed seven tests. The mappings identify concrete
proof targets for this supplement only.

## Replay

First prepare the pinned tools, default and stage2 dependencies with the
[crate commands](../../README.md). From the version directory run

```sh
bash aeneas/cloning/verify.sh
```

The runner requires Python 3.12 and the existing aarch64-apple-darwin build
cache. It checks release files against the source lock, validates the selected
tool receipt and extractor binaries, and uses a fresh Cargo target and Lake
package under .work/runs. It reuses the stage2 dependency cache and assumes
the configured Rust and Lean installations. Only the generated package and
its proofs are built afresh. The printed directory retains each Charon input,
source-coordinate records, Lean modules, 60 mappings, proof logs, native
results and input fingerprints. The build and axiom audit are independent
of the managed verification receipt.

## Correspondence and trust

* [Call sites](extract.py) select the default clone_from and the derived
  clone for each concrete type. No anchor is a theorem target. Charon reads
  the locked crate directly. The helper checks source filenames against the
  release before relocating those coordinates.
* Charon monomorphization erases a shared-reference lifetime needed by
  Aeneas. The generator restores one static region per model before Lean
  translation. For Crc it checks the referent against the static algorithm
  field. For Digest it checks that the explicitly static anchor selects the
  field type shared with the reference clone receiver. It also names
  anonymous temporaries. No executable operation or generated Lean body is
  edited. This recovery is a reviewed correspondence assumption.
* For Crc, the external function for cloning a nested array of Copy integers
  returns the same value. The generator checks the external signature for
  every specialization. This models the standard library's array copy and
  leaves its underlying pointer read outside the proof. Digest cloning uses
  the extracted reference clone and Aeneas's scalar model.
* Each theorem states success and equality of the returned value or updated
  destination with the source. The checks allow only propext, Classical.choice
  and Quot.sound transitively. The separate native suite exercises finite
  examples, including cloning, continuing updates and finalization.
