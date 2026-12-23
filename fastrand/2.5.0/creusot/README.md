# fastrand 2.5.0 — Creusot follow-up

Read the [results](results.md), [specification](specification.md) and
[source correspondence](correspondence.md) together. The goal is to check
consumer logic that Aeneas could not translate. This independent Cargo
workspace contains verification adaptations. It never modifies the restored
release, the Aeneas model or either verifier.

## Reproduce

Use aarch64-apple-darwin with the [locked Creusot 0.14.0 toolchain](toolchain.lock.json)
and Python 3.11. Start from here without activating the parent Aeneas environment.
Restore the parent registry source first if needed. The commands below assume the
archive, model crates and native toolchains are available locally.

```bash
python3.11 ../../../scripts/aeneas-manage.py setup .. --sources-only --offline
bash scripts/probe.sh
python3.11 scripts/verify.py
```

The diagnostic script prints its temporary directory and deliberately probes
untranslatable inputs. Its exit status is not a proof. The verifier launches
Cargo in a fresh directory outside the repository to isolate the ancestor
Cargo patch. It compares generated modules and Why3 root names against
`targets.json`, disables the prover cache and checks both proof trees and
Why3 sessions. Native tests use the pinned release archive separately.
A successful execution requires both proof and native success. For reviewed
changes, `python3.11 scripts/verify.py --inventory` generates a draft to
inspect before adjusting the expected targets. It never proves the draft.
