# CLAP-LEX-002 — A bare dash passes the negative-number test

## Identity and classification

clap_lex 1.1.2 release implementation, likely false positive, specification question. Reproduced at pinned inputs on 2026-12-14. Open, not reported upstream. [Inputs, command, log digest and controls](README.md).

## Expected behavior and observation

The examples for `ParsedArg::is_negative_number` all have digits. The implementation describes decimal forms with digits before a possible dot. A standalone sign contains no digits and has a dedicated standard-I/O classification.

```rust
let args = clap_lex::RawArgs::new(["-"]);
let arg = args.next(&mut args.cursor()).unwrap();
assert!(arg.is_stdio());
assert!(!arg.is_negative_number());
```

The final assertion fails. The [regression test](reproduce.rs) also checks that `-3` passes. The short flags for `-x` initially fail the number test but pass after consuming the only flag, when `is_empty()` is true.

## Cause, impact and regression

In src/lib.rs lines 316–320 and 432–434 both predicates can pass an empty string to `is_number` (line 492). The loop performs no iterations and the no-exponent branch returns true. Callers that check numbers before standard I/O may misclassify a bare dash. This is a heuristic with no explicit disjointness promise, and the short-flag documentation recommends testing before iteration. The empty-input result is confirmed, while the intended contract needs clarification.

Rejecting empty numeric candidates in the helper would cover both cases. Callers can guard on `!arg.is_stdio()` or nonempty short flags. A proof of the actual empty-input behavior would still leave the stronger digit requirement unsatisfied.
