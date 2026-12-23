# diff 0.1.13 with Creusot

The [contract goals](specification.md) describe the intended algorithm.
The [results](results.md) record the accepted scope. Read the
[assumptions and source changes](correspondence.md) before applying them
to the release.

Use the Creusot 0.14.0 release, the matching creusot-std dependency and
the [locked toolchain](toolchain.lock.json) on aarch64-apple-darwin.
The default installation prefix is ~/.local/share/creusot-v0.14.0.
CREUSOT_DATA_HOME can select a different data directory. Install rust-src
for the pinned nightly and cache the locked dependencies in advance.
The source archive is shared with the version's independent Lean profile.
From this directory run

```sh
bash ../scripts/setup.sh --sources-only
python3.11 scripts/verify.py
```

The second command starts a separate Creusot environment in a fresh
temporary workspace outside repository Cargo configuration. Cargo is
offline. The Why3 server needs local socket access. The runner fingerprints
tools, models, drivers and sources, enumerates roots with Why3 and checks
the full inventory against targets.json. Each root needs both a closed
Why3find proof tree and a valid Why3 session. No solver cache is used.
Logs and the original generated proof files are kept under .work/runs.
The separate native comparison uses the locked registry archive.
The --inventory option drafts the inventory without solving goals.

For release front-end diagnostics run bash scripts/probe.sh with no option,
then with --no-comparisons, --without-lines and --slice-only in turn.
Each stages the release library in the verification package and loads
creusot_std. The latter three omit the PartialEq derive. The final two
also omit one or both string functions to isolate the next error. The
commands are expected to fail. Inspect compile.log at the printed path.
