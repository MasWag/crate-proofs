# BITFLAGS-002 — A generated name lookup accepts an empty string

- Crate/version `bitflags/2.13.2`
- Component release implementation
- Kind `implementation-bug`
- Confidence `reproduced-at-pinned-inputs`
- Resolution open
- First observed and last reproduced 2026-11-30
- Upstream report `not-reported`
- Upstream fix `not-checked`

## Expected and observed behavior

The generated inherent `from_name` documentation promises `None` for an empty input. The `flag_name` attribute accepts `""` on a nonzero flag. With that attribute on a flag of value 1, `Flags::from_name("")` returns bits `Some(1)` and `<Flags as bitflags::Flags>::from_name("")` returns `None`. Both methods return bits `Some(2)` for an ordinary flag name of that value.

## Reproduction and evidence

Use the [pinned harness](README.md#reproduction-command) with `--bin empty_name` to run [empty_name.rs](../repros/src/bin/empty_name.rs), SHA-256 `523ad0d615b7b40b51107889bd1504381d42cab74875e1e5690b95947f91c7df`. The native run exited zero after asserting the reported behavior. Its local-only log `../../.work/native-findings/empty_name.log` has SHA-256 `1153cd82187eef40e326eccd85242c251234adf47f0824a5f6adebaf2d175752`. The primary reviewer independently reran this reproducer with the same command and observed the same output and zero exit status. The local-only review log `../../.work/native-findings/empty_name-primary-review.log` has SHA-256 `095498c19ca33c3e821c8cc842db06df36843bd19b5fa9ee26bc8c65a220dfa2`.

## Cause and scope

The inherent implementation generated in `src/public.rs` compares the input directly with configured name strings, including the empty string. The trait default in `src/traits.rs` checks for empty input before looking up flags. The textual parser uses the trait and handles empty input at the tokenization stage, so this reproducer concerns lookup directly. The source tests acknowledge undefined parser behavior on exotic renamed strings. That caveat does not alter the explicit empty-input promise for inherent lookup.

An early empty-input check in the generated inherent method would match its documentation and the trait method. A regression should exercise both lookup paths on a generated type carrying an empty rename. No patched behavior was tested.
