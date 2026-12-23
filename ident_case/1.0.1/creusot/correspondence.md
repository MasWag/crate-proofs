# Source correspondence

The proof build is the crates.io release `src/lib.rs` with `source.patch` applied. The patch
only adds lines (the runner rejects any `-` line):

- `#[cfg(creusot)] extern crate creusot_std;` and a `cfg(creusot)` import of `check`, `ensures` and `DeepModel`;
- `#[cfg_attr(creusot, derive(DeepModel))]` on `RenameRule`, required by creusot-std's `PartialEq` model;
- `#[cfg_attr(creusot, check(terminates))]` and `#[cfg_attr(creusot, ensures(result == RenameRule::None))]` on `Default::default`;
- `#[cfg(not(creusot))]` (with a comment) on `apply_to_variant`, `apply_to_field` and `impl FromStr`,
  which removes these blocked items from the proof build only.

Under `cfg(not(creusot))` every addition is inert, so the native build compiles exactly the release
code; the runner's native step runs the release unit tests and doctest. The manifest is replaced by
`Cargo.toml` (adds the proof-only `creusot-std` dependency; edition is still the 2015 default).
