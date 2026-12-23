# Local results for bytesize 2.9.0

On 2026-12-23, the [Creusot profile](README.md) closed
**83/83 roots** across 41 modules in [the inventory](targets.json).
The fresh run used Creusot 0.14.0 on aarch64-apple-darwin with caching disabled.
The input and tool fingerprints were unchanged, and the proof trees and Why3
sessions agreed with the expected roots.

The 38 selected release bodies include 26 inherent methods with explicit
termination checks and 12 conditional generic conversions. Several overlap
the Aeneas arithmetic coverage. The saturating_mul body now has a checked
all-input clamping contract. In a scratch Coma copy, replacing the overflow
result with zero left the saturating multiplication goal open.

The native comparison passed all 121 pairs of arithmetic inputs and the
unit conversion boundaries.

The local run is under `.work/runs/run-5yt12bes/`. Its `result.json` SHA-256 is
`b46ae6bd7b0a3ebc5b389a0d8327f9eb09b928ae26e2791561216dd23bcc4a46`.
The generated artifacts were rechecked against the manifest. Native outcomes
are recorded separately in `native-tests.log`.
