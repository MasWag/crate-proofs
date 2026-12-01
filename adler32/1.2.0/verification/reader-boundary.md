# Generic reader extraction boundary

The default-feature `adler32<R: std::io::Read>` operation is outside the
audited model. These probes ran against the checksum-pinned unchanged
release using the [managed tool pins](../aeneas/profiles/default/toolchain.lock.json)
on aarch64-apple-darwin.

From the version workspace with the pinned Charon and Aeneas on PATH and
`RUSTUP_TOOLCHAIN=nightly-2026-09-17`, the first selection was:

```sh
mkdir -p .work/probe-reader
charon cargo --preset=aeneas --start-from crate::adler32 \
  --dest-file .work/probe-reader/adler32.llbc -- --lib --locked --offline
aeneas -backend lean -dest .work/probe-reader .work/probe-reader/adler32.llbc
```

The generated reader, loop and checksum calls were present. The model also
introduced `core.io.error.Error` and `alloc.io.read.Read.read.default` as
axioms and lacked an interface contract on arbitrary Read implementations.
The version-local acceptance check rejects these axiom-bearing files.

A second selection added `--include core::io::error::Error` and
`--include alloc::io::read::Read::read` to the Charon command and used a fresh
directory. Aeneas emitted a partial file after rejecting
`&raw mut (*buf) with_metadata(copy buf.metadata)` in
`/rustc/library/core/src/io/borrowed_buf.rs:66:33`.
That operation is reached through the trait's default method. The file still
had opaque dependencies. Neither reader model was included in the proof.

| Local artifact in `.work/` | SHA-256 |
| --- | --- |
| `probe-reader/Adler32.lean` | `a76909ab59f2c7c9d2fe1ddc2aaa1f94be6e2aa8c1779e85ed6795f743e7f5ff` |
| `probe-reader/aeneas.log` | `8dd2f70bfc55462c623ca2e0199525187c916ea820da6e13ba4d9c0bb7bee9fd` |
| `probe-reader-included/Adler32.lean` | `195c3c24dd41a724d5772507dbc07b3fa59d9703a9f341e1ec0a03511f294d47` |
| `probe-reader-included/aeneas.log` | `6821ed98023bd4e57aa77b72304aa2c5ceb11e2d933b3783c7f442267c13e5b2` |

The native reader tests and differential controls are separate evidence.
