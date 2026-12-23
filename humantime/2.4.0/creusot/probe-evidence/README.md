# Phase-1 standard-library probes (Creusot 0.14.0)

These diagnostic probes were run before the profile, with the pinned tools from
[../toolchain.lock.json](../toolchain.lock.json), in a scratch workspace outside the
repository. They are not proofs of humantime. Each probe asks for a fact that only a std
contract can supply, so an unproved goal means that no usable contract exists. Local
scratch path prefixes are removed from the logs.

[std-boundaries/lib.rs](std-boundaries/lib.rs) is the final probe source. Two probes were
neutralised after the logs below showed their failure: P13's `match s { "ns" => .. }` and
P20's `&b[19..] != b"+00:00"` are now placeholder bodies.

| Probe | Construct | Result | Log |
| --- | --- | --- | --- |
| P1 | `Duration::new`, `as_secs`, `subsec_nanos` | supported (creusot-std `std/time.rs`); proved | [prove.log](std-boundaries/prove.log) |
| P2 | `Duration::ZERO` | supported: Creusot evaluates the const body `Duration::from_nanos(0)`, which has a contract; `ZERO@ = 0` proved | prove.log |
| P3 | `UNIX_EPOCH + d` (`SystemTime: Add<Duration>`) | no contract ("calling external function `add` with no contract will yield an impossible precondition"); needs a trusted std model | [compile-4-ok.log](std-boundaries/compile-4-ok.log), prove.log |
| P17 | `SystemTime::duration_since` | no contract; needs a trusted model | compile-4-ok.log |
| P4 | `str::chars` / `Chars::next` | **blocked**: `Chars` does not implement creusot-std `IteratorSpec` (E0277 on `it.next()`). The orphan rule rules out adding that impl outside creusot-std. `chars` itself has no contract | [compile-1-chars.log](std-boundaries/compile-1-chars.log) |
| P16 | `Chars::as_str` | no contract | compile-4-ok.log |
| P5 | `str::as_bytes` | no contract | compile-4-ok.log |
| P6 | `str::ends_with` | no contract | compile-4-ok.log |
| P15 | `&s[a..b]` on `str` | no contract (`index`) | compile-4-ok.log |
| P19 | `"…".len()` on a string literal | translates, but the literal is an opaque Why3 `string` with no link to `view_str`; `len = 20` unprovable. Separately, creusot-std's `char::to_utf8` is opaque, so even ASCII byte lengths are unknown | prove.log |
| P13 | `match s { "ns" => .. }` (`&str` literal pattern) | **blocked**: "Unsupported constant expression" | [compile-2-strmatch.log](std-boundaries/compile-2-strmatch.log) |
| P14 | `s == "0"` (`str: PartialEq`) | translates; trait contract over deep models; proved (`ensures true`) | prove.log |
| P20 | `&b[19..] != b"+00:00"` (byte-string literal) | **blocked**: compiler panic, `creusot/src/backend/term.rs:567:43: not yet implemented` (`lower_literal`). Minimized to `b == b"+0"` in [byte-literal-ice/](byte-literal-ice/lib.rs) | [compile-3-ice.log](std-boundaries/compile-3-ice.log), [byte-literal-ice/compile.log](byte-literal-ice/compile.log) |
| P7 | `char::to_digit` | no contract; needs a trusted std model (added in `src/std_model.rs`) | compile-4-ok.log |
| P8 | `char::is_whitespace` | no contract | compile-4-ok.log |
| P9 | `str::to_owned` | supported (creusot-std `ToOwned for str`); proved | prove.log |
| P10 | `String: PartialEq` against views | the trait contract compares `String::deep_model`, which creusot-std defines as the view but does not open; `result = (a@ = b@)` unprovable without an added contract | prove.log |
| P11 | `String: Clone` | no specific contract (generic `Clone` has no postcondition); `result@ = a@` unprovable | prove.log |
| P12 | `Formatter::write_str` | declared by creusot-std with no postcondition; translates, but output text is unmodelled | prove.log |
| P21, P22 | `slice::last`, `slice::get`, `u8 as char` | supported; proved | prove.log |
| P18, P23 | derived `PartialEq`/`Clone`/`Ord`/`Default`/`Hash` | derived `PartialEq`/`PartialOrd`/`Ord` require a `DeepModel` (compile error without one). With one, the trait refinement goals fail because a derived impl has no contract. The derived enum `eq` body translates `discriminant_value` as `assert false`. Derived `Hash` calls a contract-less std `hash`. A derived `DeepModel` on a newtype with a private field is rejected ("less-visible item"); a hand-written `#[logic(open(super))]` impl works | prove.log |
