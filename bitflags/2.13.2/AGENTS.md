# bitflags 2.13.2 verification

- Run setup and verification with `bash scripts/setup.sh` and `bash scripts/verify.sh` from this workspace. Use `--offline` after the pinned archives, toolchain, Cargo dependencies, and Lean dependencies are cached.
- The default profile targets `aarch64-apple-darwin` with Rust's `example_generated` feature. Keep the released sources under the managed `.work/source` restoration path. The independent Cargo workspace preserves the release's build surface.
- Keep the concrete extraction tied to the released source. The generic extraction uses the reviewed module-path patch in a separately reconstructed source view. Keep both generated Lean files byte-exact with their respective extraction output.
- Use the Aeneas and Lean verification skill for extraction, contracts, and theorem audit. Keep native reproduction, native tests, tool blockers, and checked Lean theorems distinct.
- Review changes against the specification and theorem inventory. Require an independent review of proof scope, correspondence, and evidence before reporting new claims.
