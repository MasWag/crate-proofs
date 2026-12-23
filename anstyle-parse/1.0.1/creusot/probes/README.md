# Creusot translation probes (2026-12-15)

Creusot 0.14.0 (`~/.local/share/creusot-v0.14.0`, Rust nightly-2026-08-03), Coma
generation only (`cargo creusot --only coma -- --lib --offline`). Probes are not proofs.

* `release-translation/`: the unchanged release `src/` (default features, `utf8parse`
  0.2.2 as a registry dependency) with only `extern crate creusot_std;` appended. It fails
  with 8 errors: derived `PartialEq` on `Params`, `State`, `Action`, `AsciiParser`,
  `Utf8Parser` and `Parser<C>` needs a `DeepModel` implementation, and the `Iterator`
  impl of `ParamsIter` needs an `IteratorSpec` implementation. These are annotation-only
  additions (precedent: `clap_lex/1.1.2/creusot`).
* `unsafe-boundaries/`: a minimal copy of the two unsafe constructs on the release paths.
  - `mem::transmute::<u8, State>` (release `state::unpack`, used by `state_change` and so
    by `advance`): "calling external function `transmute` with no contract will yield an
    impossible precondition". A proof would need a trusted standard-library model for
    transmuting a `u8` into a particular `#[repr(u8)]` enum, which is crate-specific and
    is not added (repository rule: no trusted application models).
  - `osc_dispatch`'s `&*(… as *const [MaybeUninit<&[u8]>] as *const [&[u8]])`:
    "Dereference of a raw pointer is forbidden in creusot: use
    `creusot_std::ghost::perm::Perm<*const T>` instead". The release body therefore
    cannot be translated without rewriting it, so the release `Parser::advance` (which
    reaches `osc_dispatch` on every OSC end) is blocked for Creusot as well as Aeneas.
