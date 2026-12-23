# Recording the bit-vec 0.10.2 Creusot proofs

The [recording crate](crate/) uses the release package name. Its source and
Why3find configuration match the verified profile byte for byte. The manifest
and lockfile differ only in the package name. [The checker](check.py) compares
these inputs and the [report](crate/proofs.toml) metadata with the local profile
and its evidence summary.

A fresh isolated copy proved the 62 modules selected in [targets.json](../targets.json).
All 125 roots matched the expected names and passed both proof-tree and
Why3-session checks. [Scoped evidence](../evidence/publication-scoped-summary.json)
covers the verification command independently of any recording or publication.
The older 27-file recording fixture log belongs to the previous selection.

From the Creusot profile root in a clean checkout of the pushed source, use
cargo-proofs 0.4.1 with Creusot 0.14.0.

```sh
source scripts/env.sh
python3.11 publication/check.py
python3.11 publication/record.py
```

The recording script runs the checker, changes to `publication/crate` and
passes each selected Coma path to `cargo proofs run -- cargo creusot`.
Cargo uses the offline setting from `scripts/env.sh`. The recorder itself
fetches the source remote before creating the detached checkout.

Inspect the saved SARIF contracts and source spans before publication.
The 0.4.1 scanner skips generic inherent paths, macro-generated functions and
trait default bodies. Proof-only helpers, laws and refinements also lack
separate public API entries. The selected proof modules and recorded API
entries therefore have different counts. The script does not publish.
