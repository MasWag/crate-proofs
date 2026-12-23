# Trusted assumptions

The proofs use unmodified Creusot 0.14.0 and the registry creusot-std 0.14.0 models. Tool
files are pinned in [toolchain.lock.json](toolchain.lock.json); the Creusot toolchain is Rust
`nightly-2026-08-03` on `aarch64-apple-darwin` (64-bit `usize`), with default features. A
proof is conditional on Creusot's translation, the Why3 prelude, the provers and the
contracts below. None of them verifies the Rust standard library.

## creusot-std 0.14.0 models used (not added here)

| Operation | creusot-std contract | Used by |
| --- | --- | --- |
| `std::time::Duration` view `d@ : Int` (total nanoseconds, `0 ≤ d@ ≤ (2^64−1)·10^9 + 999 999 999`) | `src/std/time.rs`, trusted opaque view | wrapper contracts, `add_current` |
| `Duration::new(secs, nanos)` | requires `secs@ + nanos@/10^9 ≤ u64::MAX`; ensures `result@ = secs@·10^9 + nanos@` | `add_current` |
| `Duration::as_secs`, `Duration::subsec_nanos` | `result@ = self@ / 10^9`, `result@ = self@ % 10^9` | `add_current` |
| `u64::checked_mul`, `u64::checked_add` | exact result or `None` on overflow | `OverflowOp::mul`/`add` |
| `Option::ok_or`, `?` on `Option` | standard constructors | `two_digits`, `OverflowOp` |
| `PartialEq`/`PartialOrd`/`Ord` trait specs over `DeepModel` | result is the logical comparison of deep models; `Duration`'s deep model is its view; `String`'s deep model is defined in `src/std/string.rs` as its view (`Seq<char>`), but the definition is not exported as open | adapted-derive `humantime::Duration` and `DurationError::eq` (the `unit` field is compared by `String::deep_model`) |

## Contracts added in this profile ([src/std_model.rs](src/std_model.rs))

Each entry cites the source in the pinned toolchain's `rust-src`
(`lib/rustlib/src/rust/library/`, `nightly-2026-08-03`). The runner fingerprints these files.

### Release variant

1. **`char::to_digit(self, radix)`**: requires `radix = 10` and ensures `Some(d)` with
   `d@ = self@ − 48` exactly when `48 ≤ self@ ≤ 57`, otherwise `None`; `check(ghost)`, so it
   terminates without side effects. Source: `core/src/char/methods.rs` `to_digit`. It
   computes `(self as u32).wrapping_sub('0' as u32)`, adjusts only when `radix > 10`, and
   returns `Some(digit)` iff `digit < radix`. A `radix` above 36 panics; the contract
   narrows to radix 10, the only radix humantime uses, and states nothing else.

### Adapted-derive variant only

2. **`<String as Clone>::clone`**: `result@ = self@`. Source: `alloc/src/string.rs`
   `impl Clone for String` (`String { vec: self.vec.clone() }`) copies the UTF-8 bytes, and
   equal UTF-8 bytes decode to the same scalar sequence.
3. **`<std::time::Duration as Clone>::clone`**: `result = *self`. Source:
   `core/src/time.rs`, `#[derive(Clone, Copy, ..)] pub struct Duration`.
4. **`<std::time::Duration as Default>::default`**: `result@ = 0`. Source:
   `core/src/time.rs` `#[derive(.., Default)] pub struct Duration { secs: u64, nanos: Nanoseconds }`
   and `core/src/num/niche_types.rs` `impl Default for Nanoseconds { fn default() -> Self { Self::ZERO } }`.
5. **`<std::time::SystemTime as Clone>::clone`**: `result = *self`. Source:
   `std/src/time.rs`, `#[derive(Copy, Clone, ..)] pub struct SystemTime(time::SystemTime)`.

Contracts 3–5 are `check(ghost)` (no panic, no effect), which matches the bodies:
derived `Clone` of a `Copy` type and a constant constructor.

## Not assumed

- No `SystemTime` arithmetic or `duration_since` model is added. The wrapper contracts
  treat `SystemTime` as an opaque value and use only logical equality.
- No model of `Chars`, `str` slicing, `str::as_bytes`, `ends_with`, string-literal views,
  `char::is_whitespace` or `fmt::Formatter` output is added. The bodies that would need
  them are not translated (see [results.md](results.md)).
- No application function is `#[trusted]`. `creusot::no_translate` bodies are never called
  by a verified body and carry no claim.
