# BITFLAGS-001 — Signed flags fail to parse their formatted high bit

- Crate/version `bitflags/2.13.2`
- Component release implementation
- Kind `implementation-bug`
- Confidence `reproduced-at-pinned-inputs`
- Resolution open
- First observed and last reproduced 2026-11-30
- Upstream report `not-reported`
- Upstream fix `not-checked`

## Expected and observed behavior

The crate's formatting section promises conversion of any flags value to and from strings. The parser documentation says unknown bits are retained. With `i8` backing storage, a single ordinary named flag of value 1, and `Flags::from_bits_retain(i8::MIN)`, reading the formatter output should produce bits `-128`. The formatter emits `"0x80"` and `parser::from_str` returns `invalid hex flag`. The control value `127` round-trips.

## Reproduction and evidence

The [pinned harness](README.md#reproduction-command) runs [signed_hex.rs](../repros/src/bin/signed_hex.rs) with `--bin signed_hex`. The source SHA-256 is `8643a638a44c67e783275bcfa0b23e636de7a644a132e383cddf7f84cbdcd567`. The native run exited zero after asserting the reported behavior. Its local-only log `../../.work/native-findings/signed_hex.log` has SHA-256 `13b1e23a1f23e0478839ac74ab57b9b8328dbc11f8368930e51f2ddd43da6cfc`. The signed `i8` case was independently reproduced earlier the same day with a separate harness.

## Cause and scope

In `src/traits.rs`, signed `WriteHex::write_hex` uses two's-complement hex formatting and signed `ParseHex::parse_hex` uses signed radix parsing, which rejects an unsigned magnitude outside the signed range. The first failure occurs in signed radix parsing before the bit value reaches `from_bits_retain`. Source review shows the same implementations are generated for the other signed widths, and the human-readable Serde implementation delegates to these text routines. This run witnesses the `i8` parser pair directly. Reproducing the parser behavior does not establish any formal parser property or affect bitwise contracts that avoid text conversion.

A fix should preserve the signed type's high bit when parsing its formatter output. A regression should check `from_str(to_writer(flags))` on the observed input and should consider compatibility with currently accepted signed tokens. No patched behavior was tested.
