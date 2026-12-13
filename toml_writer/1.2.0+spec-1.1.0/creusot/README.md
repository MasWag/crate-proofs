# Creusot checks for toml_writer

Restore the parent source with its setup script. Use the macOS arm64 installation
of Creusot 0.14.0 in ~/.local/share/creusot-v0.14.0 and the binaries specified in
toolchain.lock.json. The runner expects locked dependencies in the local cache.

Run `python3.11 scripts/verify.py` from this directory. It stages an independent
workspace under /private/tmp to avoid ancestor Cargo configuration, checks tool
and source hashes, compares actual Coma roots with targets.json, and requires
complete proof trees and valid Why3 sessions with caching disabled. The native
test suite runs separately against the pinned archive. Results appear under
.work/runs. Use `--inventory` only to draft a new list for review.

The separate diagnostic `bash scripts/probe.sh` prints a temporary path and
is expected to fail compilation. It loads creusot_std alongside the original
source with both std and alloc enabled. See [results](results.md) and
[correspondence](correspondence.md) for proof limits.

For the three isolated standard library diagnostics run
`bash scripts/boundaries.sh`. Inspect compile.log and proof.log in the
printed directory. The three failing goals are deliberately kept outside
the positive inventory.
