# Local results for untrusted 0.9.0

On 2026-12-23, the [Creusot profile](README.md) closed
**99/99 roots** across 34 modules in [the inventory](targets.json).
The fresh run used Creusot 0.14.0 on aarch64-apple-darwin with caching disabled.
The input and tool fingerprints were unchanged, and the proof trees and Why3
sessions agreed with the expected roots.

The 23 selected handwritten release bodies include all three callback APIs
and the bulk reader. Twelve have explicit termination checks. The remaining
eleven establish partial correctness. The two handwritten Debug implementations
and Reader::skip are excluded. In a scratch copy of the generated Coma, changing
the successful read_byte cursor increment to two left vc_read_byte open.

The archive and native overlay each passed 13 release tests and two additional
tests for read boundaries and callback behavior.

The local run is under `.work/runs/run-3v52ce7w/`. Its `result.json` SHA-256 is
`9de57d63690123fdbefb93e4bfd62136642ae0a3c91e588f57edc9fcd0708aff`.
The generated artifacts were rechecked against the manifest. Native outcomes
are recorded separately in `native-tests.log`.
