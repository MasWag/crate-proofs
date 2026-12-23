# Creusot 0.14.0 translation probes for mime 0.3.18 (2026-12-15)

Probes compiled the release `src/lib.rs` and `src/parse.rs` with `cargo creusot --only coma`
in a fresh directory outside the repository Cargo configuration. Each blocker below was
observed and is recorded with the adaptation (if any) that the verification copy makes.

| Release construct | Observation | Handling in the verification copy |
| --- | --- | --- |
| `pub const` values whose initialisers use private fields (`Name`/`Mime` constants) | error: cannot make `Name::source` transparent in `STAR` (less-visible item) | constants marked `#[trusted]`; no claim about constants |
| `s.bytes().enumerate()`, `iter.next()` on `Enumerate<Bytes>` (parser), `chars().next()` (`MimeIter::next`) | no `IteratorSpec` for std `Bytes`/`Chars`; it cannot be implemented for foreign types | trusted contract-free shims `enumerate_bytes`, `next_byte`, `first_char_len` wrap exactly the release expressions |
| `static TOKEN_MAP` | error: unsupported definition kind (static) | `const TOKEN_MAP` (same value) |
| loops of `parse`, `params_from_str`, `MimeIter::next` | Creusot ICE: `no entry found for key` in `backend/optimization/invariants.rs:119` (invariant inference) | these bodies, `lower_ascii_with_params` and `is_token` are `#[trusted]` without contracts: not verified, no claim |
| `impl Iterator for MimeIter` / `Params` | requires `IteratorSpec` | `produces`/`completed` defined as `true` (laws hold; adds no assumption used by any claimed goal, but clients learn nothing about produced sequences) |
| `PartialEq`/`PartialOrd`/`Ord` impls for `Mime`, `Name`, `&str` | require `DeepModel` with a common model type; Creusot specifies `eq`/`cmp` as equality/order of deep models | `DeepModel = Seq<char>` (the text) so the crate type-checks; the trait refinements are false for mime's case-insensitive and parameter-aware comparisons and are not claimed |
| `str` range indexing `&s[..b]`, `&s[a..b]`, `&s[a..]` | no creusot-std specification | trusted std-boundary model `src/str_model.rs` (char-boundary precondition, returns the characters between the byte offsets) |
| Rust 2015 edition, `::STAR_STAR` paths, `#![deny(warnings)]`, `...` range patterns in a unit test | creusot-std macros need a 2018+ edition | edition 2021, `crate::` paths, `#![allow(deprecated, unused_imports)]`, `..=` in the test |
