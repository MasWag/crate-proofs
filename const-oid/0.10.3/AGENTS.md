# const-oid 0.10.3 verification

Use the repository's Aeneas and Lean skill and this version's managed `default`
profile. The formal target is `aarch64-apple-darwin` with no optional features.
Use the version-local setup and verification scripts. Native comparisons invoke
the pinned native Rust toolchain separately.

Keep the checksum-pinned release under ignored `.work/source` and derive the
extraction source using `scripts/derive.py`. The supported adaptation is the
reviewed diff under `verification/adaptation`. Never edit generated Lean.
Read the specification and theorem inventory before modifying the proof scope.
Check named theorem and axioms using the managed runner.

The primary reviews the source adaptation, independent specifications, proof
inventory and reports. Keep failed probes outside the maintained proof library.
