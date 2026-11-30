# Creusot verification results

A fresh run with Creusot 0.14.0 on `aarch64-apple-darwin` closed all 232
Why3 roots across 100 generated files. The inventory includes executable
bodies, iterator sequence laws, trait refinements, and composition lemmas.
Compilation, the three uncached prover batches, and the independent evidence
audit succeeded. The restored release, compiled source, pinned Rust core,
local standard models, and installed tools matched their recorded inputs.
[Run summary](evidence/summary.json) · [Local archive descriptor](evidence/archive.json)

The verified adaptation covers the all and named masks, exact first-match
name lookup, and all four iterators. The checked iterator laws describe
successful sequences and separate completion transitions. The named-prefix
lemma relates residual bits to the initial remaining word and the union of
the emitted masks. A terminating consumer of the values iterator reconstructs
the source under normal construction. The generic algorithms use explicit
lawful dispatch contracts. The checked `u32` implementation supplies a
concrete bit representation for arbitrary declaration tables.

The generic strict parser and the unsigned `u32` retaining and truncating
parsers have checked termination, first-error behavior, and successful mask
results. Their contracts observe the no-std error kind. The text model uses
the pinned library's string and radix operations at their documented
boundaries. [Text boundaries](text-boundaries.md)

The five separate native comparisons against the checksum-verified release
passed. They compare declaration scans, iterator order, residual behavior,
hidden constructor arguments, and Unicode and radix parser cases.
The [correspondence record](correspondence.md) describes the adapted runtime
bodies and the remaining release-equivalence obligation.

## Diagnostics and open scope

The probe using the BV32 equality predicate as the sole premise left a
word-equality goal open. The installed Why3 theory contains a BV32
extensionality axiom, and the pinned Z3 bitvector driver removes that axiom
from its tasks. The accepted `u32_mask_injective` lemma uses equality of the
modeled bit-position sets and explicitly exposes equality of the in-range
bits before deriving word equality. This is a checked bridge in the
supplied bitvector vocabulary.

The separate generated-example bodies remain open. A probe of its unrolled
named-mask constant, in bitwise mode with the string emptiness contract,
retained open leaves. The concrete name-lookup probe exposes a distinct
literal-to-scalar-view obligation because Creusot lowers literal names to
Why3 string constants and leaves their scalar views opaque. These probes
do not extend the verified generic algorithms to the macro-generated
bodies. Release collection traits, signed and other-width parsing, owned
error strings, writers, formatting, and roundtrips have separate obligations.
[Coverage ledger](coverage.md)

The archive is retained locally in `.work/evidence-archives`; its hash is not a public download link. To check the retained bundle, extract the archive into a fresh directory and
invoke the auditor on its `run-l5c80sff` directory.

```sh
python3.11 bitflags/2.13.2/creusot/scripts/audit.py /path/to/run-l5c80sff
```
