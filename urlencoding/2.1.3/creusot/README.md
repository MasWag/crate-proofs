# Creusot verification of urlencoding 2.1.3

The [intended contracts](specification.md) describe the goal. The
[results](results.md) distinguish proved operations, external models and
untested or unproved properties. The verification fork lives in src and
has its own lockfile. No feature flags are required by the release.

On macOS arm64, restore the release with the parent setup script using
`--sources-only`. Use Creusot 0.14.0 in ~/.local/share/creusot-v0.14.0
or set CREUSOT_DATA_HOME to its data directory. Install the versions
in toolchain.lock.json, rust-src and the Cargo dependencies in advance.
From this directory run

```sh
python3.11 scripts/verify.py
```

The runner stages the inputs under /private/tmp and uses offline Cargo.
Why3 requires local socket access. The runner checks versions and hashes,
compares every generated Coma module and root with targets.json, requires
closed Why3find proof trees and valid Why3 sessions without a proof cache,
then compares the release and verification fork in debug and optimized builds.
Run directories under .work/runs retain the logs. The optional --inventory
mode drafts a list of goals without proving them.

For separate front-end diagnostics, run `bash scripts/probe.sh` and
`bash scripts/probe.sh --no-comparisons`. Both are expected to fail.
See compile.log inside each printed temporary directory. The first loads
creusot_std with unchanged release bodies. The second also removes comparison
and hash derives to expose library boundaries in the implementation.
