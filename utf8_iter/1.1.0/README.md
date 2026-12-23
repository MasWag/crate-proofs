# utf8_iter 1.1.0 verification

The [default profile](aeneas/profiles/default/specification.md) uses unmodified
registered Aeneas and Charon, with Lean 4.35.0 on macOS arm64. It verifies selected
generic byte-slice iterator contracts against the independently defined UTF-8
partition. See the [results](aeneas/profiles/default/results.md) and
[API mappings](aeneas/profiles/default/proofs.toml) for the exact scope.

The [source lock](source.lock.json) pins the published crate and its full file
inventory. The release [Cargo.lock](Cargo.lock) pins utf_types 1.0.0. Native Cargo
tests run on this restored release. The extraction workspace is separately derived
and checked from the locked inputs. Its changes are recorded in
[verification/adaptations](verification/adaptations).

From this version directory, prepare and run the profile:

```sh
bash scripts/setup.sh
bash scripts/verify.sh --offline
```

Use the offline flag with a prepared tool, Cargo, registry and Lake cache. The
scripts isolate Cargo's working directory from the repository's ancestor config.
Verification compares every regenerated Lean model, cleans and rebuilds the local
Lake package, audits the named theorems and checks that the inputs stay identical.
It records native tests separately.

See [native checks](verification/native/README.md) and
[findings](verification/findings) for release observations. Formal outputs and
diagnostic logs stay local under `.work/`.
