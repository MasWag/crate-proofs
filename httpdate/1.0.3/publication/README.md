# Record the additional httpdate 1.0.3 contracts

Use the [Creusot 0.13 archive recorder](../../../form_urlencoded/1.2.2/publication/README.md)
from this version directory with the same command and environment. The
[archive pin](archive.json) identifies the full local run, and the
[API map](api-map.json) selects the 13 additional public bodies. The original
Coma was emitted with source spans disabled. The reviewed body-to-declaration
map uses the pinned source bytes, associated implementation names, and
declaration lines. The recorder checks the exact callable and source contract
through its Rust API scanner.

The four original parsing and formatting APIs are covered by proofs.rs
report 6. This profile records the remaining selected public bodies with a
closed proof and applicable closed refinement. The full archive also records
the bounded `From<SystemTime>` body and its separate open unconditional
refinement. The importer checks that the refinement remains open and the
recorder omits any corresponding API claim.
