# diff 0.1.13

The [managed default profile](aeneas/profiles/default/results.md) checks
the LCS computation and traceback at the helper level. See the
[specification](aeneas/profiles/default/specification.md) for the mathematical
guarantees and [DIFF-001](verification/findings/DIFF-001.md) for the table
size failure reproduced on the release.

Run from this directory on aarch64-apple-darwin using the tool versions
in [the lock](aeneas/profiles/default/toolchain.lock.json).

```sh
bash scripts/setup.sh
bash scripts/verify.sh
```

After fetching the pinned dependencies both commands accept --offline.
AENEAS_LAKE_CACHE may point to previously prepared Lake packages. The
manager checks their revisions. The release is restored into .work/source.
The native runner stages it in a separate directory so the upstream relative
fixture paths work and Cargo does not inherit the repository patch. The
extractor launches Cargo from a neutral directory for the adapted helpers.
Run bash scripts/probe.sh after preparation for separate diagnostics on
each public entry point. Those failed translations are outside the passing
verification inventory. No source changes to either verifier are required.
