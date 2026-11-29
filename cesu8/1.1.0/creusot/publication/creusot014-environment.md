# Creusot 0.14.0 compatibility run

The source snapshot uses the released Creusot model crates and the 0.14
sequence API. A checked concatenation step makes the decoder’s loop-invariant
preservation explicit. A local external specification for `str::as_bytes`
gives the byte-equality contract used by the 0.15 model. The previous runtime
adaptations remain covered by the [exact release diff](../evidence/release-to-creusot014.diff).

The launcher and compiler were built offline from the unmodified official
`v0.14.0` tag at `65349025c67e69fcd7479f1f420fa5904f69bc27` using the
tag's Rust nightly `nightly-2026-08-03`. The packaged `creusot-std`,
`creusot-std-proc` and `pearlite-syn` 0.14.0 models identify the preceding
release packaging commit `076d267640135628ea98b90494b0a2b328f90de7`. Their
source files agree with those in the tag.

Use a separate Creusot data directory and put the 0.14 launcher first on
`PATH`. Set both `CREUSOT_DATA_HOME` and `CESU8_CREUSOT_DATA` to that data
directory. Install the 0.14 compiler at
`toolchains/nightly-2026-08-03/bin/creusot-rustc` within it. Copy the tag's
`creusot-install/creusot_why3.conf` there and the tag's generated prelude to
`share/why3find/packages/creusot/creusot` within it. Use Why3 commit
`05bf4ddf55cb3042f34c3bc0ed3aff56a226978a` and Why3find commit
`0f054b93c86ac7ba20bca7df5d1563a9a4434a30`. The run used Z3 5.3.2 and
Alt-Ergo 2.6.4 on aarch64-apple-darwin. Why3 needs local solver socket access.

From the package directory in the isolated checkout, run

```sh
bash scripts/verify.sh
```

The runner uses a fresh build directory and checks the Why3find proof trees
and Why3 session trees against an independent reconstruction of the Coma
roots. The native run uses `tests/run-native.sh` with the restored release
cache and `CESU8_NATIVE_CARGO_CONFIG` pointing to an empty Cargo configuration
file in a neutral location.
