# Local cross-check of the default rule

This [fixture](crate/) exercises the sole claimed Creusot target on the
unchanged `RenameRule::default` body. It duplicates the total-success theorem
`IdentCaseProofs.default_is_none` in the [Aeneas release profile](../../aeneas/profiles/default/results.md).
The draft is retained locally. It adds no new API coverage.

Use `python3.11 publication/check.py` from the Creusot profile directory to
check the release hash, add-only patch, model inputs and proof selection.
The [evidence summary](../evidence/summary.json) contains the full-profile and
isolated-fixture evidence hashes. The fixture proof checks D1 separately
because the release-derived equality implementation and refinement remain
open. The source keeps those derives.

To repeat the standalone check without touching the maintained fixture,
run these commands from the Creusot profile directory.

```sh
source publication/env.sh
python3.11 publication/check.py
work=$(mktemp -d /private/tmp/ident-case-cross-check.XXXXXXXX)
cp -R publication/crate "$work/"
cd "$work/crate"
cargo creusot --no-cache --why3session verif/ident_case_rlib/impl_Default_for_RenameRule/default.coma
```

This checks the selected proof and does not invoke a recorder or upload.
