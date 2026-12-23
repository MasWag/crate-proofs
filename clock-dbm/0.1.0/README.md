# clock-dbm 0.1.0 release replay

[Report #38](https://proofs.rs/report/38) records 70 selected claims.
The [publication summary](verification/publication-summary.md) explains the
historical proof and native counts. See the [scope ledger](verification/plan.md)
for the algorithm contracts and exclusions.

Use the release's own Creusot 0.14.0 environment. From the repository root run

```sh
python3 clock-dbm/0.1.0/scripts/verify.py
```

The wrapper checks the archive digest and compares each distributed file
with the release. It restores the two omitted CI workflows and two historical
logs from the archive only in the temporary workspace. To check just those
inputs, pass `--check-source`. The publication copy adds report metadata.

Full replay uses a fresh directory under `/private/tmp`, the release lockfile,
the pinned installation at `~/.local/share/creusot-v0.14.0`, a Cargo cache and
local Why3 sockets. It runs the upstream gate, fingerprints inputs and audits
sessions. New logs and evidence remain local under `.work/evidence/`.
