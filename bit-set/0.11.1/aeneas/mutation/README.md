# Joint replay of five bit-set mutations

From the version directory with the pinned default tools and dependencies
prepared, run `bash aeneas/mutation/verify.sh`. This extracts the five original
methods together. It compiles the same [shrink](../shrink/README.md) and
[set-operation](../operations/README.md) proofs against the joint extraction,
with combined [external types](TypesExternal.lean) and
[definitions](FunsExternal.lean). The API contracts and restrictions are
unchanged. See [results](results.md) for the evidence.

To audit the standalone recording, copy its `proofs` directory to a fresh
build directory, prepare its pinned Lake dependencies and run `lake build`
there. From the version directory, use the replay path printed by the
verification script and the standalone build path.

```sh
python3 ../../verification/check-recording.py publication/recordings/mutation \
  --replay "$REPLAY" --build "$BUILD"
```
