# BITFLAGS-003 — Matching macro can reevaluate or skip its input

- Crate/version `bitflags/2.13.2`
- Component release implementation
- Kind `specification-question`
- Confidence `reproduced-at-pinned-inputs`
- Resolution open
- First observed and last reproduced 2026-11-30
- Upstream report `not-reported`
- Upstream fix `not-checked`

## Expected and observed behavior

The `bitflags_match!` documentation presents the macro as an alternative to Rust's `match` and describes ordered equality checks. A reader applying ordinary match evaluation would expect one input evaluation, including when the only arm is a wildcard. The documentation describes an `if` expansion and leaves the input evaluation count implicit.

When compared with the `A` and `B` arms in order, the input expression yields the empty flags value on its first evaluation and `B` on its second. The macro chooses the `B` arm and records two evaluations. When the only arm is a wildcard, it records zero evaluations.

## Reproduction and evidence

Use the [pinned harness](README.md#reproduction-command) with `--bin match_evaluation` to run [match_evaluation.rs](../repros/src/bin/match_evaluation.rs), SHA-256 `4d86a83396da7a60ca5993d44fe6ae5b91c711d20c5f13f92586b86b7fe965af`. The native run exited zero after asserting the reported behavior. Its local-only log `../../.work/native-findings/match_evaluation.log` has SHA-256 `b6c8515e67a13958ff27d5b4f9323b099d49e7ae989c2e7ae2d7e30bb6371fc5`. The primary reviewer independently reran this reproducer with the same command and observed the same output and zero exit status. The local-only review log `../../.work/native-findings/match_evaluation-primary-review.log` has SHA-256 `2c2da599b27763a39057cfe390d6599950dfc5dc422fe44267ed9398bd7499a8`.

## Cause and scope

The recursive macro in `src/lib.rs` emits the input expression separately for each reached non-wildcard arm. The wildcard rule emits only the result. An expression with side effects can therefore change which arm is selected, and a wildcard-only expression can skip a side effect entirely. The macro documentation could explicitly state the evaluation rule. Callers needing one evaluation can bind the input to a local before invoking the macro.
