# strsim 0.11.1 Creusot fallback

This independent workspace uses the unmodified Creusot 0.14.0 toolchain. It follows the [version's functional contracts](../specification.md) and keeps the accepted Aeneas profile separate.

- [Contract design](specification.md)
- [Coverage and open obligations](coverage.md)
- [Standard-library assumptions](assumptions.md)
- [Source correspondence](correspondence.md)
- [Local verification results](results.md)

Activate the Creusot 0.14.0 installation for macOS arm64 before running these commands. Set `CREUSOT_DATA_HOME` to the pinned installation data directory and put its `cargo-creusot` launcher on `PATH`. [Toolchain fingerprints](toolchain.lock.json) identify the tools this runner accepts.

```sh
python3.11 scripts/verify.py
python3.11 scripts/audit.py .work/runs/<run-id>
```

Run these commands from this directory. The verifier stages the workspace in a fresh directory under `/private/tmp` to avoid the repository Cargo patch. The verifier and provers need to be able to use a local Unix socket. The checker re-reads generated goals and validates their corresponding retained proof trees and sessions. Native comparisons run separately against the pinned registry source.
