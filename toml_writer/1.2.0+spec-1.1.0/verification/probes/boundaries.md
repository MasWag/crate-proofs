# Translation probes

After setup run `bash scripts/probe-boundaries.sh` in the version directory.
It prints a temporary path for the logs and partial models. This diagnostic uses
the release bodies with the extraction manifest and adds two entry points
to reach the float and slice implementations. These models are excluded from Lean proofs.

- The inline table and string writers encounter early returns inside loops.
- Slice emission fails context matching. The float implementation encounters an improperly typed constant.
- The key constructor loses the metric calculation body and uses opaque byte iterators and ASCII checks.
- The integer writer depends on opaque format arguments and write_fmt.
- Writer dispatch reaches mutually recursive traits which Aeneas warns will not type-check.

The selected profile isolates scans, choices, token writes and integer dispatch.
Closing the remaining rendering goals also requires contracts for UTF-8 boundaries,
formatters, callback effects and their composition over the outer loops.
