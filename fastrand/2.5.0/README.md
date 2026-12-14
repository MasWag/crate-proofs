# fastrand 2.5.0

The [Aeneas results](aeneas/profiles/default/results.md) distinguish checked
contracts from native tests and unverified consumers. See the
[functional specification](aeneas/profiles/default/specification.md) and
[extraction diagnostics](verification/coverage.md).

## Findings

* [FASTRAND-001](verification/findings/FASTRAND-001.md) gives a seed where
  fork creates identical parent and child states despite the documented promise.
* [FASTRAND-002](verification/findings/FASTRAND-002.md) records a capacity panic
  for an empty iterator as a specification question.

## Reproduction

The crates.io index checked on 2026-12-14 listed 2.5.0 as the latest
non-yanked release. The [archive inventory](source.lock.json) pins its bytes.
The outer workspace redirects package paths into the restored .work/source
and uses the packaged Cargo.lock. Both the release source and the Aeneas and
Charon checkouts are unchanged. The [tool lock](aeneas/profiles/default/toolchain.lock.json)
also records a separate cargo-proofs preparation patch.

Run on aarch64-apple-darwin from this directory with the pinned tools and
Python 3.11. Fetch the test dependencies from a neutral directory to avoid
the parent repository's Cargo settings.

```bash
bash scripts/setup.sh
root="$PWD"
(cd "$(mktemp -d)" && cargo +1.94.1 fetch --locked --manifest-path "$root/Cargo.toml")
bash scripts/verify.sh --offline
```

The native runner stages the authenticated package outside the repository.
It runs the upstream tests, checks a build without default features, and
executes focused optimized and debug witnesses. The boundary test catches two
expected panics. The proof uses the default features only. The extraction
wrapper launches Cargo in a neutral directory while preserving the explicit
manifest. Use `bash scripts/probe.sh` after setup for the excluded families.
