# Verification assumptions

The proof uses Creusot 0.14.0, the matching registry `creusot-std` 0.14.0 models, and the
Why3, Why3find, Z3 and Alt-Ergo files pinned in [toolchain.lock.json](toolchain.lock.json).
The host is `aarch64-apple-darwin` with 64-bit `usize`. Default features only (`utf8`).
The compiler and the shipped models supply integer and bitvector semantics (the
`perform_action` body of utf8parse is checked in Creusot's `bitwise_proof` mode), `char`
scalar validity, `u8 as char`, `Vec`, `Option` and tuple models, and the trait-level
`PartialEq` contract (`result == (self.deep_model() == rhs.deep_model())`).

## Standard-library contracts added by this workspace

[src/std_model.rs](src/std_model.rs) adds the following contracts. They are about the Rust
standard library only. No application function, table or algorithm is trusted.

| Operation | Assumed contract | Pinned source | Not guaranteed |
| --- | --- | --- | --- |
| `core::char::from_u32_unchecked(i: u32) -> char` (M2) | Requires `i@ <= 0x10FFFF` and `i@` not in `0xD800..=0xDFFF` (a Unicode scalar value); ensures `result@ == i@`; terminates. | `core/src/char/mod.rs` (`from_u32_unchecked`) and `core/src/char/convert.rs`; the `core` safety contract | Behaviour for non-scalar arguments (undefined behaviour in Rust; excluded by the precondition, which the utf8parse proof discharges through `L-DECODE-SCALAR`). |
| `<[T; 2] as Default>::default`, `<[T; 16] as Default>::default`, `<[T; 32] as Default>::default` | Each element satisfies `T::default`'s postcondition. | `core/src/array/mod.rs` (`impl Default for [T; N]` for `N <= 32`, element-wise `T::default()`) | Other array lengths; evaluation order or panics of a user `T::default` (only `u8`, `u16` and `(usize, usize)` are used here, whose contracts are shipped by `creusot-std`). |

The array contracts are used only by the `Default` derives on the path of `NEW`,
`DEFAULT-U8` and `DEFAULT-GEN` (`Params` and `Parser` fields).

## Model notes

* `Vec::default` / `Vec::new` (`osc_raw`) use the shipped model `result@ == Seq::empty()`.
  Capacity and allocation are not modelled.
* The `utf8parse::Parser` view is an explicit decoding of `(state, point)`; the type
  invariant `U8P-INV` is the round trip `proper_prefix(self@) && enc(self@) == (state, point)`
  (`encodes` in [src/utf8parse/model.rs](src/utf8parse/model.rs)). These are checked
  definitions and lemmas, not assumptions.
* Logic definitions that read private fields are exported through a checked postcondition
  `#[ensures(result == <definition>)]` because Creusot 0.14 refuses an `open` logic body
  that is more visible than the fields it reads. Each such postcondition is proved against
  its body in the generated goals.

## Excluded, not assumed

* `osc_dispatch` (anstyle-parse) is marked `#[cfg_attr(creusot, creusot::no_translate)]`.
  Its body is not translated and no contract is attached, so nothing is assumed about it;
  every caller (`perform_action`, `perform_state_change`, `advance`) is excluded from the
  claimed results. The marker exists only because Creusot rejects the raw-pointer
  dereference in its body (probe `probes/unsafe-boundaries`).
* `core::mem::transmute::<u8, State>` / `::<u8, Action>` (used by `state::unpack`) has no
  contract. No model is added; `unpack`, `state_change` and their callers are excluded.
* Termination: `#[check(terminates)]` is checked for `types::State::advance` and the
  `from_u32_unchecked` model. `utf8parse::Parser::advance`, `perform_action`,
  `Utf8Parser::add`, the derived impls and `Parser::new` are partial-correctness results
  (they call generic receiver methods or derived impls that are not declared terminating);
  all of them are loop-free and non-recursive.
