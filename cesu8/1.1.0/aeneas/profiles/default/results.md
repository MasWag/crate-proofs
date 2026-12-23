# Unchanged release verification

The managed `default` run passed on 2026-11-29 UTC for `aarch64-apple-darwin` with default Cargo features. It restored and checked the crates.io release inventory, reproduced the maintained Lean model byte for byte, rebuilt the local Lake package, audited four named theorems, and checked equal before/after fingerprints. [Run summary](evidence/summary.json) · [Local archive descriptor](evidence/archive.json)

| Private release helper | Checked observation |
| --- | --- |
| `enc_surrogate` | Every U+D800–U+DFFF code unit returns its exact three-byte encoding. |
| `dec_surrogate` | Any two input octets return the exact unsigned integer specified by their low six bits and the fixed prefix. |
| `dec_surrogates` | A canonical high/low surrogate pair satisfying the caller's byte-range checks returns the exact four UTF-8 bytes for its scalar. |
| `unicode::utf8_char_width` | Every octet returns the specified width, including zero for invalid lead octets. |

Each theorem uses the total `WP.spec` of the pinned backend. It requires a successful outer `Result` and the postcondition on its returned value. The transitive audit allows only `propext`, `Classical.choice` and `Quot.sound`. [Theorem inventory](theorems.json) · [Proof source](proofs/Proofs.lean)

Native Rust 1.94.1 tests passed separately, with 2 unit, 6 integration and 5 documentation tests. The integration tests include an independent exhaustive oracle over 1,112,064 Unicode scalar values, selected strings and malformed inputs, and the decoder fast-path discrepancy. The inherited Cargo configuration supplied an unused `creusot-std` patch and the runner checked stable configuration hashes and absence before and after the run.

Public release coverage is **0 of 6** conversion and compatibility functions. Release conversion extraction and standard library modeling blockers are recorded separately from these helper proofs. The audit depends on the pinned Charon and Aeneas translation, the backend models and the Lean kernel. Aeneas and Charon were unpatched. [Extraction boundaries](../../../verification/boundaries.md) · [Tool lock](toolchain.lock.json) · [Adapted profile](../core_adapted/results.md)

Local run directory `../../../.work/runs/default-9u9e_kgg`. Its pipeline result SHA-256 is `1a07eeaf6da97fc99d651f6f0787597a68e52f6cb3ab33b67f2801894615dbd3`.

