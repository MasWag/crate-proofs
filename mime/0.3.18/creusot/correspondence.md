# Release correspondence of the Creusot verification copy

`src/lib.rs` and `src/parse.rs` start from the locked release files. Changes (all listed in
[verification/translation.md](verification/translation.md)):

1. Edition 2021 with `crate::` instead of `::` paths; `#![deny(warnings)]` replaced by
   `#![allow(deprecated, unused_imports)]`; `...` → `..=` in the unit test `test_lookup_tables`.
2. `static TOKEN_MAP` → `const TOKEN_MAP` (same 256 values).
3. Trusted, contract-free shims replace `s.bytes().enumerate()`, `iter.next()` and
   `s[i..].chars().next().unwrap().len_utf8()` with calls that evaluate exactly those
   expressions.
4. `#[trusted]` (no contract, body not verified) on `parse`, `params_from_str`,
   `lower_ascii_with_params`, `is_token`, `MimeIter::next` and the constants.
5. Verification-only additions: contracts on the functions in specification.md, logic
   functions (`source_chars`, `semicolon_log`, `essence_end`, `subtype_end`),
   `IteratorSpec` impls with unconstrained `produces`/`completed` (no claimed goal uses them), `DeepModel` impls (text only; they make the comparison trait specifications false, and no claimed goal references them), and
   the trusted standard-library model `src/str_model.rs`.

Executable bodies of the claimed functions are the release bodies unchanged. The native
comparison (`scripts/native-comparisons.sh`, `native/comparison.rs`) builds the release and
this copy in debug and optimized modes and compares parse results, accessors, parameter
lists, `size_hint`, `get_param`, `Mime == &str`, `Name == &str` and complete `MimeIter`
sequences on every string of up to five characters over 12 symbols plus extra inputs.
This is finite evidence, not equivalence.
